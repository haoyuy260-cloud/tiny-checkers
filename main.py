import json,os,urllib.request as U
F="abcdefgh"
S=[[a*4+b//2 if 0<=a<8 and 0<=b<8 and not(a+b)%2 else-1 for a,b in((r+1,f+1),(r+1,f-1),(r-1,f+1),(r-1,f-1))]for q in range(32)for r,f in[(q>>2,(q&3)*2+(q>>2&1))]]
R=[(7-r)*4+(7-f-((7-r)&1))//2 for q in range(32)for r,f in[(q>>2,(q&3)*2+(q>>2&1))]]
MT=[100+[0,2,4,8,14,22,34,0][q>>2]+(4 if 2<=f<=5 else-3 if f in(0,7)else 0)+3*(q<4)for q in range(32)for f in[(q&3)*2+(q>>2&1)]]
KT=[290+int(3.5-max(abs(q//4-3.5),abs(f-3.5)))*4 for q in range(32)for f in[(q&3)*2+(q>>2&1)]]
MD=((0,1),(2,3));AD=(0,1,2,3);CR=(7,0)
def bt(x):
 while x:
  l=x&-x;yield l.bit_length()-1;x^=l
def GC(b,w,k,s):
 o=b if s==0 else w;res=[]
 for q in bt(o):
  kg=(k>>q)&1;ds=AD if kg else MD[s]
  def dfs(c,b,w,k,pa):
   p=w if s==0 else b;an=0
   for d in ds:
    m=S[c][d]
    if m<0 or not(p>>m)&1:continue
    l=S[m][d]
    if l<0 or(b|w)>>l&1:continue
    nb,nw,nk=b,w,k
    if s==0:nw=w&~(1<<m);nb=b&~(1<<c)|1<<l
    else:nb=b&~(1<<m);nw=w&~(1<<c)|1<<l
    if kg:nk=k&~(1<<c)&~(1<<m)|1<<l
    else:nk=k&~(1<<m)&~(1<<c)
    if not kg and l>>2==CR[s]:
     nk|=1<<l;res.append((pa+(l,),nb,nw,nk,1));an=1
    elif dfs(l,nb,nw,nk,pa+(l,)):an=1
    else:res.append((pa+(l,),nb,nw,nk,1));an=1
   return an
  dfs(q,b,w,k,(q,))
 return res
def GQ(b,w,k,s):
 o=b if s==0 else w;oc=b|w;res=[]
 for q in bt(o):
  kg=(k>>q)&1
  for d in(AD if kg else MD[s]):
   t=S[q][d]
   if t<0 or oc>>t&1:continue
   nb,nw,nk=b,w,k
   if s==0:nb=b&~(1<<q)|1<<t
   else:nw=w&~(1<<q)|1<<t
   if kg:nk=k&~(1<<q)|1<<t
   elif t>>2==CR[s]:nk=k|1<<t
   else:nk=k&~(1<<q)
   res.append(((q,t),nb,nw,nk,0))
 return res
def GM(b,w,k,s):
 c=GC(b,w,k,s)
 return(c,1)if c else(GQ(b,w,k,s),0)
def EV(b,w,k):
 v=m=mo=0
 for o,sg in((b,1),(w,-1)):
  for q in bt(o):
   T=KT if(k>>q)&1 else MT;x=T[q if sg>0 else R[q]]
   v+=sg*x;m+=sg*x
   for d in(AD if(k>>q)&1 else MD[0 if sg>0 else 1]):
    t=S[q][d]
    if t>=0 and not(b|w)>>t&1:mo+=sg
 n=b.bit_count()+w.bit_count()
 return v+m*(24-n)//96+3*mo
M=100000;TT={}
class X(Exception):pass
def SE(b,w,k,s,dp,a,be,pl,nc,pp,q=0):
 global ND,BM;ND+=1
 if ND>NL:raise X()
 if nc>=40:return 0
 ky=(b,w,k,s);e=TT.get(ky);tm=None
 if e:
  tm=e[3]
  if pl>0 and not q and e[0]>=dp:
   if e[2]==0:return e[1]
   if e[2]==1:a=max(a,e[1])
   else:be=min(be,e[1])
   if a>=be:return e[1]
 if q:
  ms=GC(b,w,k,s);ic=1
  if not ms:
   if not GQ(b,w,k,s):return-M+pl
   v=EV(b,w,k);return v if s==0 else-v
 else:
  ms,ic=GM(b,w,k,s)
  if not ms:return-M+pl
  if pp>=400:return 0
  if dp<=0:
   if ic:return SE(b,w,k,s,0,a,be,pl,nc,pp,1)
   v=EV(b,w,k);return v if s==0 else-v
 ms.sort(key=lambda m:-((1<<30)if m[0]==tm else 0)-(10**6+len(m[0])*999 if m[4]else 0))
 bst=-M-1;bm=None;a0=a
 for m in ms:
  pa,nb,nw,nk,cp=m
  sc=-SE(nb,nw,nk,1-s,dp-1,-be,-a,pl+1,0 if cp else nc+1,pp+1,q)
  if sc>bst:bst=sc;bm=pa
  if sc>a:a=sc
  if a>=be:break
 if pl==0:BM=bm
 if not q:TT[ky]=(dp,bst,0 if a0<bst<be else 1 if bst>=be else 2,bm)
 return bst
def CH(b,w,k,s,nc,pp):
 global ND,NL,BM
 ms,_=GM(b,w,k,s)
 if not ms:return None
 if len(ms)==1:return ms[0]
 n=b.bit_count()+w.bit_count()
 bs=8500 if n>=20 else 13000 if n>=12 else 21000
 if pp>80:bs=min(bs,5000)
 bst=ms[0];ND=0;dp=1
 while dp<=30:
  NL=bs;BM=None
  try:SE(b,w,k,s,dp,-M-1,M+1,0,nc,pp)
  except X:break
  if BM:
   for m in ms:
    if m[0]==BM:bst=m;break
  if ND>=bs:break
  dp+=1
 return bst
def PP(t):
 p=t.split();b=w=k=0
 for i,ch in enumerate(p[0]):
  v="bBwW".find(ch)
  if v>=0:
   if v<2:b|=1<<i
   else:w|=1<<i
   if v&1:k|=1<<i
 return b,w,k,0 if p[1]=="b" else 1,int(p[2])
def PO(u,pa,bo):
 rq=U.Request(u+pa,data=json.dumps(bo).encode(),headers={"content-type":"application/json"})
 with U.urlopen(rq)as rs:return json.load(rs)
u=os.environ["MAKEFUN_ENV_URL"]
while True:
 g=PO(u,"/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  b,w,k,s,nc=PP(g["position"]);lg=g["legal_moves"]
  mv=CH(b,w,k,s,nc,g["plies"])
  st="".join(F[(x&3)*2+(x>>2&1)]+str(x//4+1)for x in mv[0])if mv else lg[0]
  if st not in lg:st=lg[0]
  g=PO(u,"/move",{"game":g["game"],"move":st})
