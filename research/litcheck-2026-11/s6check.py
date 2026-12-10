import sys,networkx as nx,subprocess
fn,idx=sys.argv[1],int(sys.argv[2])
line=[l for l in open(fn).read().split('\n') if l.strip()][idx-1]
G=nx.from_sparse6_bytes(line.strip().encode())
G=nx.convert_node_labels_to_integers(G)
with open('/tmp/e.txt','w') as f:
    f.write(f"{G.number_of_nodes()} {G.number_of_edges()}\n")
    for u,v in G.edges(): f.write(f"{u} {v}\n")
print(fn,idx,subprocess.run(['./ecc','/tmp/e.txt'],capture_output=True,text=True).stdout.strip())
