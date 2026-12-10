import Splay.Relaxed
import Splay.CompilerLift

/-! Tree form of the bounded-gap minimum row. Its outermost group is
the outermost constructor. Conversion reverses the group order to read
the true minimum-spine forest from its near end. -/
namespace DequeSplay.Relaxed
open Forest Tree RightCompiler RootPreparation

namespace SpineMatch
def append (m n : SpineMatch) : SpineMatch := match m with
  | .done=>n
  | .single x X rest=>.single x X (rest.append n)
  | .pair x X y Y rest=>.pair x X y Y (rest.append n)
@[simp] theorem before_append (m n : SpineMatch) : (m.append n).before=m.before++n.before := by
  induction m <;> simp_all [append,before]
@[simp] theorem after_append (m n : SpineMatch) : (m.append n).after=m.after++n.after := by
  induction m <;> simp_all [append,after]
@[simp] theorem links_append (m n : SpineMatch) : (m.append n).links=m.links++n.links := by
  induction m <;> simp_all [append,links]
@[simp] theorem singles_append (m n : SpineMatch) : (m.append n).singles=m.singles+n.singles := by
  induction m <;> simp_all [append,singles] <;> omega

def rename (f : Nat→Nat) : SpineMatch→SpineMatch
  | .done=>.done
  | .single x X m=>.single (f x) (X.rename f) (m.rename f)
  | .pair x X y Y m=>.pair (f x) (X.rename f) (f y) (Y.rename f) (m.rename f)
@[simp] theorem before_rename (f : Nat→Nat) (m : SpineMatch) : (m.rename f).before=m.before.rename f := by
  induction m <;> simp_all [rename,before,Forest.rename]
@[simp] theorem after_rename (f : Nat→Nat) (m : SpineMatch) : (m.rename f).after=m.after.rename f := by
  induction m <;> simp_all [rename,after,Forest.rename]
@[simp] theorem links_rename (f : Nat→Nat) (m : SpineMatch) :
    (m.rename f).links=m.links.map (fun (x,y)=>(f x,f y)) := by
  induction m <;> simp_all [rename,links]
@[simp] theorem singles_rename (f : Nat→Nat) (m : SpineMatch) : (m.rename f).singles=m.singles := by
  induction m <;> simp_all [rename,singles]

end SpineMatch

inductive NearMatch where
  | source (x : Nat) (tail : Tree)
  | single (outer : Nat) (right : Tree) (lower : NearMatch)
  | pair (outer : Nat) (outerRight : Tree) (inner : Nat) (innerRight : Tree) (lower : NearMatch)
  deriving Repr

namespace NearMatch
def before : NearMatch→Tree
  | .source x r=>.node x .nil r
  | .single a A m=>.node a m.before A
  | .pair b B a A m=>.node b (.node a m.before A) B
def after : NearMatch→Tree
  | .source _ r=>r
  | .single a A m=>.node a m.after A
  | .pair b B a A m=>.node a m.after (.node b A B)
def sourceName : NearMatch→Nat
  | .source x _=>x
  | .single _ _ m | .pair _ _ _ _ m=>m.sourceName
def children : NearMatch→Forest
  | .source _ r=>encode r
  | .single _ _ m | .pair _ _ _ _ m=>m.children
def singles : NearMatch→Nat
  | .source ..=>0
  | .single _ _ m=>m.singles+1
  | .pair _ _ _ _ m=>m.singles
def pairs : NearMatch→Nat
  | .source ..=>0
  | .single _ _ m=>m.pairs
  | .pair _ _ _ _ m=>m.pairs+1
def spine : NearMatch→SpineMatch
  | .source ..=>.done
  | .single x X m=>m.spine.append (.single x (encode X) .done)
  | .pair y Y x X m=>m.spine.append (.pair x (encode X) y (encode Y) .done)
@[simp] theorem source_shape (m : NearMatch) :
    encode m.before=.cons m.sourceName m.children m.spine.before := by
  induction m <;> simp_all [before,spine,children,sourceName,encode,SpineMatch.before,one]
@[simp] theorem result_shape (m : NearMatch) : encode m.after=m.children++m.spine.after := by
  induction m <;> simp_all [after,spine,children,encode,SpineMatch.after,one]
@[simp] theorem spine_singles (m : NearMatch) : m.spine.singles=m.singles := by
  induction m <;> simp_all [spine,singles,SpineMatch.singles]
@[simp] theorem spine_pairs (m : NearMatch) : m.spine.links.length=m.pairs := by
  induction m <;> simp_all [spine,pairs,SpineMatch.links]
theorem inorder (m : NearMatch) : m.before.inorder=m.sourceName::m.after.inorder := by
  rw [←encode_labels,←encode_labels (t:=m.after),source_shape,result_shape]
  simp [Forest.labels]
theorem depth (m : NearMatch) : rightDepth m.after≤rightDepth m.before+1 := by
  cases m <;> simp [after,before,rightDepth] <;> omega
def raise (d : Nat) : NearMatch→NearMatch
  | .source x R=>.source (d+x) (raised d R)
  | .single a A m=>.single (d+a) (raised d A) (m.raise d)
  | .pair b B a A m=>.pair (d+b) (raised d B) (d+a) (raised d A) (m.raise d)
@[simp] theorem raise_before (d : Nat) (m : NearMatch) : (m.raise d).before=raised d m.before := by
  induction m <;> simp_all [raise,before,raised]
@[simp] theorem raise_after (d : Nat) (m : NearMatch) : (m.raise d).after=raised d m.after := by
  induction m <;> simp_all [raise,after,raised]
@[simp] theorem raise_singles (d : Nat) (m : NearMatch) : (m.raise d).singles=m.singles := by
  induction m <;> simp_all [raise,singles]
@[simp] theorem raise_pairs (d : Nat) (m : NearMatch) : (m.raise d).pairs=m.pairs := by
  induction m <;> simp_all [raise,pairs]
@[simp] theorem raise_source (d : Nat) (m : NearMatch) : (m.raise d).sourceName=d+m.sourceName := by
  induction m <;> simp_all [raise,sourceName]

end NearMatch
end DequeSplay.Relaxed
