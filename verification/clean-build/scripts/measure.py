# measure.py <repeats> <out json line label> -- cmd...: wall time and peak RSS of the process tree's largest process
import sys,os,time,resource,statistics
n=int(sys.argv[1]); cmd=sys.argv[4:]; ts=[]; peak=0
for i in range(n):
    t=time.monotonic(); pid=os.fork()
    if pid==0:
        f=os.open('/dev/null',os.O_WRONLY); os.dup2(f,1); os.dup2(f,2); os.execvp(cmd[0],cmd)
    _,st,ru=os.wait4(pid,0); ts.append(time.monotonic()-t); peak=max(peak,ru.ru_maxrss)
    if st: print('exit',os.waitstatus_to_exitcode(st))
print(f"{sys.argv[2]:42s} median {statistics.median(ts):6.2f} s  min {min(ts):6.2f}  max {max(ts):6.2f}  peak {peak/1024:7.0f} MiB  n={n}")
