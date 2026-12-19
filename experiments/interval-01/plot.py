from pathlib import Path
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.ticker as ticks

d=Path(__file__).resolve().parents[2] / 'output/interval-01'
base,wide='#226499','#C84C28'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':'#173140',
                     'axes.labelcolor':'#41586A','xtick.color':'#41586A','ytick.color':'#41586A'})
fig,axes=plt.subplots(1,2,figsize=(11,4.6))
fig.subplots_adjust(left=.074,right=.975,bottom=.17,top=.75,wspace=.21)
for i,ax in enumerate(axes,1):
    n=0
    for key,label,c in [('control','I = [1/4, 4/5]',base),('trial','I = [0, 1]',wide)]:
        y=json.loads((d/f'{key}{i}.json').read_text())['round_counts']
        n=max(len(y)-1,n)
        ax.plot(range(len(y)),y,label=label,color=c,lw=2.3)
        ax.scatter(len(y)-1,y[-1],s=36,c=c,zorder=3,edgecolors='white',lw=1)
    ax.set_title(['$\\mathcal{F}_1$   {31313}', '$\\mathcal{F}_2$   {31313, 13131}'][i-1],loc='left',pad=10,fontsize=13)
    ax.set_xlabel('Deletion round',labelpad=6)
    ax.set_axisbelow(True)
    ax.grid(axis='y',color='#DFE6EB',lw=.8)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0,pad=5)
    ax.yaxis.set_major_formatter(ticks.FuncFormatter(lambda v,p: f'{v/1e6:g}M' if v else '0'))
    ax.yaxis.set_major_locator(ticks.MultipleLocator(250000 if i==1 else 1000000))
    ax.xaxis.set_major_locator(ticks.MultipleLocator(10 if n<110 else 20))
    ax.set_xlim(-.7,n+1)
    if i==2:ax.set_ylim(-160000,6300000)
fig.text(.06,.913,'Rows remaining after each round',size=16,weight='bold')
fig.legend(*axes[0].get_legend_handles_labels(),loc='upper right',bbox_to_anchor=(.985,.982),ncol=2,frameon=False)
fig.savefig(d/'rounds.png',dpi=155)
