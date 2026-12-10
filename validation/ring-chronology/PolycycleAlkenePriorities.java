import com.simolecule.centres.Digraph;
import com.simolecule.centres.Edge;
import com.simolecule.centres.rules.Rule1a;
import com.simolecule.centres.rules.Rule1b;
import com.simolecule.centres.rules.Rules;
import java.util.*;

/** Fresh endpoint physical priorities on explicit neutral monoalkenes. Run on Java 17+. */
public final class PolycycleAlkenePriorities {
  static final class Mol extends CentresProbe {
    Mol() { super("polycycle"); }
    int atom(int z) { elements.add(z); return elements.size()-1; }
    void link(int a, int b, int order) { edges.add(new int[]{a,b,order}); }
    int attach(int a, int z) { int b=atom(z); link(a,b,1); return b; }
    @Override public int getBondOrder(Integer b) { return edges.get(b)[2]; }
    void hydrogens() {
      int size=elements.size();
      for (int a=0;a<size;a++) {
        int v=0; for (int b:getBonds(a)) v+=getBondOrder(b);
        int remaining=(elements.get(a)==6 ? 4 : 1)-v;
        if (remaining<0) throw new AssertionError("invalid valence");
        for (int h=0;h<remaining;h++) attach(a,1);
      }
    }
  }

  // A rooted path is retained only while expanding it. Each branch gets its
  // own ancestry, even when several paths end at the same molecular atom.
  record Tree(int z, int mark, List<Tree> children) {}
  static Tree unfold(Mol m, ArrayList<Integer> path,boolean span) {
    int n=path.size(), a=path.get(n-1), parent=path.get(n-2);
    List<Tree> children=new ArrayList<>();
    for (int b:m.getBonds(a)) {
      int v=m.getOther(b,a), z=m.getAtomicNum(v);
      int pos=path.indexOf(v);
      if (v!=parent) {
        if (pos>=0) children.add(new Tree(z, span ? n-pos : m.getNumAtoms()-pos, List.of()));
        else {
          path.add(v); children.add(unfold(m,path,span)); path.remove(n);
        }
      }
      if (m.getBondOrder(b)==2 && !(v==parent && v==path.get(0)))
        children.add(new Tree(z,0,List.of()));
    }
    return new Tree(m.getAtomicNum(a),0,children);
  }

  // Separate lists preserve each parent boundary including zero children.
  // Before enqueuing fully ranked children, Centres compares each parent's
  // immediate list in shallow order and again in full branch order.
  record Key(List<List<Integer>> groups) implements Comparable<Key> {
    public int compareTo(Key other) {
      int n=Math.min(groups.size(), other.groups.size());
      for (int i=0;i<n;i++) {
        var a=groups.get(i); var b=other.groups.get(i);
        for (int j=0;j<Math.min(a.size(),b.size());j++) {
          int c=Integer.compare(a.get(j),b.get(j)); if (c!=0) return c;
        }
        int c=Integer.compare(a.size(),b.size()); if(c!=0) return c;
      }
      return Integer.compare(groups.size(),other.groups.size());
    }
  }
  record Ranked(Tree tree, Key atoms, Key origins) {}
  static int value(Ranked x, boolean origins) { return origins ? x.tree.mark : x.tree.z; }
  static Key encode(Tree root,List<Ranked> children,boolean origins) {
    var shallow=new ArrayList<>(children);
    shallow.sort(Comparator.comparingInt((Ranked x)->x.tree.z)
        .thenComparingInt(x->origins ? x.tree.mark : 0).reversed());
    var deep=new ArrayList<>(children);
    deep.sort((a,b)->{int c=b.atoms.compareTo(a.atoms);
      return c==0 && origins ? b.origins.compareTo(a.origins) : c;});
    // Interleave child blocks breadth-first, using a queue of actual parents.
    // Descendant block boundaries are retained by the Ranked keys' level widths.
    var groups=new ArrayList<List<Integer>>();
    groups.add(List.of(origins ? root.mark : root.z));
    groups.add(shallow.stream().map(x->value(x,origins)).toList());
    groups.add(deep.stream().map(x->value(x,origins)).toList());
    int[] cursor=new int[deep.size()], width=new int[deep.size()];
    Arrays.fill(cursor,1); Arrays.fill(width,1);
    boolean more=true;
    while(more) {
      more=false;
      for(int i=0;i<deep.size();i++) {
        var child=deep.get(i);
        var rows=(origins ? child.origins : child.atoms).groups;
        int next=0;
        for(int j=0;j<width[i];j++) {
          var local=rows.get(cursor[i]++); groups.add(local); next+=local.size();
          groups.add(rows.get(cursor[i]++));
        }
        width[i]=next; more|=next>0;
      }
    }
    return new Key(groups);
  }
  static Ranked rank(Tree x) {
    var children=x.children.stream().map(PolycycleAlkenePriorities::rank).toList();
    return new Ranked(x,encode(x,children,false),encode(x,children,true));
  }
  static int[] independent(Mol m,int root,int a,int b,boolean span) {
    var x=rank(unfold(m,new ArrayList<>(List.of(root,a)),span));
    var y=rank(unfold(m,new ArrayList<>(List.of(root,b)),span));
    int c=Integer.signum(x.atoms.compareTo(y.atoms));
    return new int[]{c,c==0 ? Integer.signum(x.origins.compareTo(y.origins)) : c};
  }
  @SuppressWarnings("unchecked")
  static int oracle(Mol m,int root,int a,int b,boolean origins) {
    var r=new Digraph<Integer,Integer>(m).init(root);
    Edge<Integer,Integer> x=null,y=null;
    for(var edge:r.getOutEdges()) {
      int v=edge.getEnd().getAtom();
      if(v==a) x=edge; if(v==b) y=edge;
    }
    var rules=origins ? new Rules<>(new Rule1a<>(m),new Rule1b<>(m)) :
                        new Rules<>(new Rule1a<>(m));
    return Integer.signum(rules.compare(Objects.requireNonNull(x),Objects.requireNonNull(y)));
  }
  static int[] check(Mol m,int root,int a,int b) {
    var s=independent(m,root,a,b,false);
    if (!Arrays.equals(s,independent(m,root,a,b,true))) throw new AssertionError("span mismatch");
    if(s[0]!=oracle(m,root,a,b,false)||s[1]!=oracle(m,root,a,b,true))
      throw new AssertionError("endpoint "+root+" ray pair "+a+","+b+" stages "+Arrays.toString(s));
    return s;
  }
  static void expect(Mol m,int root,int a,int b,int one,int both) {
    if(!Arrays.equals(check(m,root,a,b),new int[]{one,both})) throw new AssertionError();
  }
  static int path(Mol m,int a,int length,int end) {
    for(int i=1;i<length;i++) a=m.attach(a,6);
    m.link(a,end,1); return end;
  }
  static int gate(Mol m,int a) {
    int exit=m.atom(6);
    path(m,a,1,exit); path(m,a,3,exit);
    return m.attach(exit,6);
  }
  static void family(int k,int stem,boolean flip,boolean gated,boolean export) {
    Mol m=new Mol(); int root=m.atom(6),other=m.atom(6); m.link(root,other,2);
    int f=m.attach(other,9),cl=m.attach(other,17);
    int left=m.attach(root,6),right=m.attach(root,6);
    int cage=flip ? right : left, pendant=flip ? left : right;
    if (gated) {cage=gate(m,cage); pendant=gate(m,pendant);}
    for(int i=0;i<stem;i++){cage=m.attach(cage,6); pendant=m.attach(pendant,6);}
    int far=m.atom(6);
    for(int i=0;i<3;i++) {
      path(m,cage,k,far);
      int c=m.atom(6); path(m,pendant,k,c); path(m,c,k,c);
    }
    m.hydrogens();
    expect(m,root,left,right,0,flip ? -1 : 1); expect(m,other,f,cl,-1,-1);
    if(export) {
      var z=new StringJoiner(","); var bonds=new StringJoiner(",");
      for(int element:m.elements) z.add(Integer.toString(element));
      for(int[] e:m.edges) bonds.add(e[0]+":"+e[1]+":"+e[2]);
      int win=flip ? right : left;
      System.out.printf("k%d-s%d-f%b-g%b\t%s\t%s\t%d:%d:%d:-1:%d\t%d:%d:%d:%d:%d%n",
        k,stem,flip,gated,z,bonds,root,left,right,win,other,f,cl,cl,cl);
    }
  }
  public static void main(String[] args) {
    boolean export=Arrays.equals(args,new String[]{"--tsv"});
    if(args.length>0 && !export) throw new IllegalArgumentException("use --tsv or no arguments");
    for(int k=3;k<=6;k++) for(int stem=0;stem<=2;stem++)
      for(boolean flip:new boolean[]{false,true}) for(boolean gated:new boolean[]{false,true})
        family(k,stem,flip,gated,export);
    if(export) return;
    // Both rays traverse the physical alkene partner before closing onto
    // the root. The two equal paths are exchanged by an automorphism.
    for(int k=2;k<=6;k++){
      Mol m=new Mol(); int a=m.atom(6),b=m.atom(6); m.link(a,b,2);
      path(m,a,k,b); path(m,a,k,b); m.hydrogens();
      for(int end=0;end<2;end++){
        List<Integer> rays=new ArrayList<>();
        for(int bond:m.getBonds(end)) if(m.getBondOrder(bond)==1) rays.add(m.getOther(bond,end));
        expect(m,end,rays.get(0),rays.get(1),0,0);
      }
    }
    System.out.println("5 symmetric bridged alkenes: all 10 endpoint pairs tied through 1b");
    Random rng=new Random(803157L); int strict=0,ties=0;
    for(int draw=0;draw<180;draw++){
      Mol m=new Mol();
      int n=5+rng.nextInt(5);
      for(int i=0;i<n;i++) m.atom(6);
      for(int i=0;i<n;i++) m.link(i,(i+1)%n,i==0 ? 2 : 1);
      int u=2+rng.nextInt(n-2),v;
      do { v=2+rng.nextInt(n-2); } while(v==u);
      // A second path (with new internal vertices) keeps this graph simple.
      path(m,u,2+rng.nextInt(3),v);
      for(int end=0;end<2;end++){
        int branch=m.attach(end,6);
        if(rng.nextBoolean()) m.attach(branch,rng.nextBoolean() ? 9 : 6);
      }
      m.hydrogens(); Collections.shuffle(m.edges,rng);
      for(int end=0;end<2;end++){
        List<Integer> rays=new ArrayList<>();
        for(int b:m.getBonds(end)) if(m.getBondOrder(b)==1) rays.add(m.getOther(b,end));
        int[] signs=check(m,end,rays.get(0),rays.get(1));
        if(signs[1]==0) ties++; else strict++;
      }
    }
    System.out.printf("180 endocyclic bridged draws: %d strict physical pairs and %d ties%n",strict,ties);
    System.out.println("48 matched theta/cycloalkyl fixtures: all cage arms first at 1b; all opposite chlorines first at 1a");
  }
}
