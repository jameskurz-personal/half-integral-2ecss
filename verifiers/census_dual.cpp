// Integer branch-and-bound, independent of enumerate.cpp.
// Only test connectivity on branches that already violate the dual price.
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
using ll=long long;
int n,m,u[48],v[48],order_[48];ll price[48],suffix[49],target;
unsigned conn[32],full;
bool linked(){
 unsigned X=1,front=1;
 while(front){
  int a=__builtin_ctz(front);front&=front-1;
  front|=conn[a]&~X;X|=conn[a];
 }
 return X==full;
}
void flip(int j){
 conn[u[j]]^=1u<<v[j];conn[v[j]]^=1u<<u[j];
}
bool ok(){
 if(!linked())return false;
 for(int i=0;i<m;i++)if(conn[u[i]]>>v[i]&1){
  flip(i);bool pass=linked();flip(i);
  if(!pass)return false;
 }
 return true;
}
bool verify(int start,unsigned banned,ll cost){
 if(cost>target)return !ok(); // a failed cut also forbids every superset
 for(int k=start;k<m&&cost+suffix[k]>target;k++){
  int i=order_[k];unsigned mask=(1u<<u[i])|(1u<<v[i]);
  if(mask&banned)continue;
  flip(i);if(!verify(k+1,banned|mask,cost+price[i]))return false;flip(i);
 }
 return true;
}
int main(){
 int cases=0;
 while(cin>>n>>m>>target){
  full=(1u<<n)-1;fill(conn,conn+n,0);
  for(int i=0;i<m;i++){
   cin>>u[i]>>v[i]>>price[i]; order_[i]=i;flip(i);
  }
  sort(order_,order_+m,[](int i,int j){return price[i]>price[j];});
  suffix[m]=0;
  for(int j=m-1;j>=0;j--)suffix[j]=suffix[j+1]+price[order_[j]];
  if(!verify(0,0,0)){cerr<<"Bad dual at "<<cases<<endl;return 1;}
  cases++;
 }
 cout<<"CERTIFIED  Independent dual checks "<<cases<<"\n";
}
