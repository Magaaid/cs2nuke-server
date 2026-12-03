// CS2 Nuke server — transfers + profile storage + version check + player market. Zero dependencies, Node 18+.
// Run:  node server.js        Env: PORT, DB_FILE, MIN_PROTO (default 3), TRUST_PROXY=1 (when behind Fly/Railway/Render/nginx)
const http=require('http'),fs=require('fs'),crypto=require('crypto'),path=require('path');
const PORT=+process.env.PORT||3000;
const DB=process.env.DB_FILE||path.join(__dirname,'db.json');
const MIN_PROTO=+process.env.MIN_PROTO||3;
const TRUST_PROXY=process.env.TRUST_PROXY==='1';
let db={users:{},auth:{},inbox:{},seen:[],profiles:{},ver:{},market:[],deliv:{}};
try{db=Object.assign(db,JSON.parse(fs.readFileSync(DB,'utf8')))}catch(e){}
// security migration: the password verifier must never be stored or served
for(const c of Object.keys(db.auth||{})){if(db.auth[c]&&db.auth[c].hash){delete db.auth[c].hash;}}
let dirty=true;
function flush(){if(!dirty)return;dirty=false;try{fs.writeFileSync(DB+'.tmp',JSON.stringify(db));fs.renameSync(DB+'.tmp',DB)}catch(e){console.error('save',e)}}
setInterval(flush,3000);
process.on('SIGTERM',()=>{dirty=true;flush();process.exit(0)});
process.on('SIGINT',()=>{dirty=true;flush();process.exit(0)});
const sha=s=>crypto.createHash('sha256').update(String(s)).digest('hex');
const rid=()=>crypto.randomBytes(8).toString('hex');
const CODE=/^[A-Z0-9]{4}-[A-Z0-9]{4}$/,TOK=/^[a-f0-9]{64}$/;
// --- rate limit per IP ---
const rl=new Map();
function limited(ip){const n=Date.now(),e=rl.get(ip)||{n:0,t:n};if(n-e.t>60000){e.n=0;e.t=n}e.n++;rl.set(ip,e);return e.n>120}
function clientIp(req){
  if(TRUST_PROXY){
    const f=req.headers['fly-client-ip'];if(f)return String(f);
    const x=String(req.headers['x-forwarded-for']||'').split(',').map(s=>s.trim()).filter(Boolean);
    if(x.length)return x[x.length-1];   // the entry added by our own proxy, not the client-supplied first one
  }
  return req.socket.remoteAddress||'';
}
// --- brute force protection per account code ---
// keyed by IP+code so an attacker cannot lock a victim out from another address
const fails=new Map();let curIp='';
const fk=code=>curIp+'|'+code;
function locked(code){const f=fails.get(fk(code));return !!(f&&f.until&&Date.now()<f.until)}
function noteFail(code){const k=fk(code),n=Date.now(),f=fails.get(k)||{n:0,t:n,until:0};if(n-f.t>600000){f.n=0;f.t=n}f.n++;if(f.n>=20)f.until=n+600000;fails.set(k,f)}
function noteOk(code){fails.delete(fk(code))}
setInterval(()=>{const n=Date.now();for(const [k,v] of rl)if(n-v.t>120000)rl.delete(k);for(const [k,v] of fails)if(n-v.t>1200000)fails.delete(k)},60000);
function auth(code,tok){
  if(!CODE.test(code||'')||!TOK.test(tok||''))return false;
  if(locked(code))return false;
  const h=db.users[code];if(!h){return false}
  const a=Buffer.from(h),b=Buffer.from(sha(tok));
  const ok=a.length===b.length&&crypto.timingSafeEqual(a,b);
  if(ok)noteOk(code);else noteFail(code);
  return ok;
}
function send(res,st,o){res.writeHead(st,{'Content-Type':'application/json','Access-Control-Allow-Origin':'*','Access-Control-Allow-Headers':'Content-Type','Access-Control-Allow-Methods':'POST,GET,OPTIONS','X-Content-Type-Options':'nosniff','Cache-Control':'no-store'});res.end(JSON.stringify(o))}
const S=(v,n)=>String(v==null?'':v).slice(0,n);
function noteVer(code,v){v=Math.floor(+v)||0;if(db.ver[code]!==v){db.ver[code]=v;dirty=true}}
function cleanItem(it){
  if(!it||typeof it!=='object')return null;
  const k=S(it.k,60),id=S(it.id,40);
  if(!/^[A-Za-z0-9_\-]+$/.test(k)||!/^[A-Za-z0-9_\-]+$/.test(id))return null;
  const f=+it.f;if(!(f>=0&&f<=1))return null;
  return {id,k,f,seed:Math.max(0,Math.min(100000,Math.floor(+it.seed)||0)),st:!!it.st,kills:Math.max(0,Math.min(1000000,Math.floor(+it.kills)||0)),cs:S(it.cs,30).replace(/[^A-Za-z0-9_\-]/g,'')};
}
const needVer=(b)=>(Math.floor(+b.v)||0)>=MIN_PROTO;
const routes={
  '/api/register':b=>{
    if(!CODE.test(b.code||'')||!TOK.test(b.token||''))return [400,{error:'bad_request'}];
    if(locked(b.code))return [429,{error:'locked'}];
    if(!db.users[b.code]){db.users[b.code]=sha(b.token);noteVer(b.code,b.v);dirty=true;return [200,{ok:true,created:true,min:MIN_PROTO}]}
    if(!auth(b.code,b.token))return [403,{error:'code_taken'}];
    noteVer(b.code,b.v);return [200,{ok:true,min:MIN_PROTO}];
  },
  '/api/send':b=>{
    if(!auth(b.from,b.token))return [403,{error:'auth'}];
    noteVer(b.from,b.v);
    if(!needVer(b))return [426,{error:'sender_old',min:MIN_PROTO}];
    const to=String(b.to||'');
    if(!CODE.test(to))return [400,{error:'bad_to'}];
    if(!db.users[to])return [404,{error:'unknown_recipient'}];
    if(to===b.from)return [400,{error:'self'}];
    if((db.ver[to]||0)<MIN_PROTO)return [409,{error:'recipient_old',min:MIN_PROTO}];
    const amount=Math.floor(+b.amount),tid=S(b.tid,64);
    if(!(amount>=1&&amount<=1000000)||!tid)return [400,{error:'bad_amount'}];
    if(db.seen.includes(tid))return [200,{ok:true,dup:true}];
    const box=db.inbox[to]||(db.inbox[to]=[]);
    if(box.length>=300)return [429,{error:'inbox_full'}];
    box.push({tid,from:b.from,nick:S(b.nick||'Игрок',16),amount,t:Date.now()});
    db.seen.push(tid);if(db.seen.length>20000)db.seen.splice(0,5000);
    dirty=true;return [200,{ok:true}];
  },
  '/api/inbox':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    noteVer(b.code,b.v);
    return [200,{items:(db.inbox[b.code]||[]).slice(0,100),min:MIN_PROTO}];
  },
  '/api/ack':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    const ids=new Set(Array.isArray(b.tids)?b.tids.map(String):[]);
    if(db.inbox[b.code]){db.inbox[b.code]=db.inbox[b.code].filter(x=>!ids.has(x.tid));dirty=true}
    return [200,{ok:true}];
  },
  // public: only salt/kdf (needed to derive the key from the password). NO verifier hash is ever returned.
  '/api/acc/auth':b=>{
    if(!CODE.test(b.code||''))return [400,{error:'bad_request'}];
    const a=db.auth[b.code];if(!a)return [404,{error:'no_profile'}];
    return [200,{salt:a.salt,kdf:a.kdf,created:a.created,nick:a.nick}];
  },
  '/api/profile/save':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    const d=b.data;
    if(!d||typeof d!=='object'||Array.isArray(d))return [400,{error:'bad_data'}];
    let size=0;const clean={};
    for(const k of Object.keys(d)){
      if(k.indexOf('cs2nuke_')!==0||typeof d[k]!=='string')continue;
      size+=k.length+d[k].length;if(size>3000000)return [413,{error:'too_big'}];
      clean[k]=d[k];
    }
    const prev=db.profiles[b.code];
    const t=Date.now();
    if(b.base&&prev&&+b.base<prev.t&&!b.force)return [409,{error:'conflict',t:prev.t}];
    db.profiles[b.code]={data:clean,friends:Array.isArray(b.friends)?b.friends.slice(0,200).map(f=>({code:S(f&&f.code,9),nick:S(f&&f.nick,16),since:+(f&&f.since)||0})):[],nick:S(b.nick,16),t};
    if(b.auth&&b.auth.salt&&!db.auth[b.code])db.auth[b.code]={salt:S(b.auth.salt,64),kdf:S(b.auth.kdf,16),created:+b.auth.created||t,nick:S(b.nick,16)};
    dirty=true;return [200,{ok:true,t}];
  },
  '/api/profile/meta':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    const p=db.profiles[b.code];return [200,{t:p?p.t:0}];
  },
  '/api/profile/load':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    const p=db.profiles[b.code];if(!p)return [404,{error:'no_profile'}];
    return [200,p];
  },
  '/api/market/all':b=>[200,{lots:db.market.slice(-400).map(l=>({id:l.id,seller:l.seller,nick:l.nick,item:l.item,price:l.price,t:l.t}))}],
  '/api/market/list':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    noteVer(b.code,b.v);if(!needVer(b))return [426,{error:'sender_old',min:MIN_PROTO}];
    const item=cleanItem(b.item);if(!item)return [400,{error:'bad_item'}];
    const price=Math.floor(+b.price);if(!(price>=1&&price<=1000000))return [400,{error:'bad_price'}];
    if(db.market.some(l=>l.item.id===item.id))return [409,{error:'dup_item'}];
    if(db.market.filter(l=>l.seller===b.code).length>=20)return [429,{error:'too_many_lots'}];
    if(db.market.length>=3000)return [429,{error:'market_full'}];
    const lot={id:rid(),seller:b.code,nick:S(b.nick||'Игрок',16),item,price,t:Date.now()};
    db.market.push(lot);dirty=true;return [200,{ok:true,id:lot.id}];
  },
  '/api/market/cancel':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    const i=db.market.findIndex(l=>l.id===b.id&&l.seller===b.code);if(i<0)return [404,{error:'no_lot'}];
    const lot=db.market.splice(i,1)[0];
    (db.deliv[b.code]||(db.deliv[b.code]=[])).push({id:rid(),lot:lot.id,item:lot.item,why:'cancel'});
    dirty=true;return [200,{ok:true}];
  },
  '/api/market/buy':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    noteVer(b.code,b.v);if(!needVer(b))return [426,{error:'sender_old',min:MIN_PROTO}];
    const i=db.market.findIndex(l=>l.id===b.id);if(i<0)return [404,{error:'no_lot'}];
    const lot=db.market[i];if(lot.seller===b.code)return [400,{error:'own_lot'}];
    db.market.splice(i,1);
    (db.deliv[b.code]||(db.deliv[b.code]=[])).push({id:rid(),lot:lot.id,item:lot.item,why:'buy'});
    const net=Math.floor(lot.price*0.95);
    (db.inbox[lot.seller]||(db.inbox[lot.seller]=[])).push({tid:'mk-'+lot.id,from:b.code,nick:'Рынок',amount:net,t:Date.now()});
    dirty=true;return [200,{ok:true,price:lot.price}];
  },
  '/api/market/claim':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    return [200,{items:(db.deliv[b.code]||[]).slice(0,50)}];
  },
  '/api/market/claimack':b=>{
    if(!auth(b.code,b.token))return [403,{error:'auth'}];
    const ids=new Set(Array.isArray(b.ids)?b.ids.map(String):[]);
    if(db.deliv[b.code]){db.deliv[b.code]=db.deliv[b.code].filter(x=>!ids.has(x.id));dirty=true}
    return [200,{ok:true}];
  }
};
http.createServer((req,res)=>{
  const ip=clientIp(req);curIp=ip;
  if(req.method==='OPTIONS')return send(res,204,{});
  if(req.url==='/'||req.url==='/api/ping')return send(res,200,{ok:true,name:'cs2nuke-server',min:MIN_PROTO});
  if(limited(ip))return send(res,429,{error:'rate'});
  const h=routes[req.url];
  if(req.method!=='POST'||!h)return send(res,404,{error:'not_found'});
  const LIM=req.url==='/api/profile/save'?3500000:20000;
  let body='',big=false;
  req.on('data',c=>{body+=c;if(body.length>LIM){big=true;send(res,413,{error:'too_big'});req.destroy()}});
  req.on('end',()=>{
    if(big)return;
    let j;try{j=JSON.parse(body||'{}')}catch(e){return send(res,400,{error:'json'})}
    if(!j||typeof j!=='object')return send(res,400,{error:'json'});
    try{const [st,o]=h(j);send(res,st,o)}catch(e){console.error(e);send(res,500,{error:'server'})}
  });
}).listen(PORT,()=>console.log('cs2nuke server on :'+PORT+' (min protocol '+MIN_PROTO+', trust proxy '+TRUST_PROXY+')'));
