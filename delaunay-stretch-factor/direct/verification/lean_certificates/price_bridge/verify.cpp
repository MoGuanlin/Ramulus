#include "delay.h"

int main(){
    cout.precision(12);
    cerr.precision(15);
    init_profile();
    compatibility();
    freeze_checks();
    center_checks();
    corner_check();
    for(int i=0;i<3;i++)delayed(i);
    cout<<"PASS price_bridge"<<endl;
}
