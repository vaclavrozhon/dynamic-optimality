import Geometry.PartialGreedyReturn
import Geometry.TraversalGenuine

namespace DequeSplit.Fringe.Cut
open DequeSplit DequeHeights
noncomputable section

/-- Only real searches advance the common exterior clock. Dates in an
unrequested subtree need merely respect strict ancestor order. -/
def tagged : Cut → Int → Cut
  | .empty,_ => .empty
  | .port l _ d r,t => .port (l.label (t+1)) t d (r.label (t+1))
  | .node l _ d r,t => .node (l.tagged (t+1)) t d (r.tagged (t+1+l.high.size))

@[simp] theorem tagged_fine_size (F : Cut) (t : Int) : (F.tagged t).fine.size=F.fine.size := by
  induction F generalizing t <;> simp_all [tagged,fine,Tree.size]

@[simp] theorem tagged_high_size (F : Cut) (t : Int) : (F.tagged t).high.size=F.high.size := by
  induction F generalizing t <;> simp_all [tagged,high,Tree.size]

@[simp] theorem tagged_high_branches (F : Cut) (t : Int) :
    (F.tagged t).high.branchCount=F.high.branchCount := by
  induction F generalizing t <;> simp_all [tagged,high,Tree.branchCount]

theorem tag_lower (F : Cut) (t : Int) : ∀s∈(F.tagged t).fine.times,t≤s := by
  induction F generalizing t with
  | empty => simp [tagged,fine,Tree.times]
  | port l s d r =>
    intro u um; simp only [tagged,fine,Tree.times,List.mem_cons,List.mem_append] at um
    rcases um with rfl|m|m
    · omega
    · have := l.label_lower _ u m;omega
    · have := r.label_lower _ u m;omega
  | node l s d r ih jh =>
    intro u um; simp only [tagged,fine,Tree.times,List.mem_cons,List.mem_append] at um
    rcases um with rfl|m|m
    · omega
    · have := ih _ u m;omega
    · have := jh _ u m;omega

theorem tag_ordered (F : Cut) (t : Int) : (F.tagged t).fine.ordered := by
  induction F generalizing t with
  | empty => trivial
  | port l s d r =>
    refine ⟨?_,l.label_ordered _,r.label_ordered _⟩
    intro v m;rcases List.mem_append.mp m with h|h
    · have := l.label_lower _ v h;omega
    · have := r.label_lower _ v h;omega
  | node l s d r ih jh =>
    refine ⟨?_,ih _,jh _⟩
    intro v m;rcases List.mem_append.mp m with h|h
    · have := l.tag_lower _ v h;omega
    · have := r.tag_lower _ v h;omega

theorem tag_fresh (F : Cut) (t : Int) (xs : List Int) (old : Below t xs) :
    (F.tagged t).fine.Fresh xs := by
  intro u m v vm; have :=F.tag_lower t u m;have :=old v vm;omega

theorem work_volume (F : Cut) (t M : Int) (xs : List Int) (b : Nat)
    (dim : xs.length=F.fine.size) (old : Below t xs) (clock : t+F.high.size≤M) :
    F.work t xs=(F.tagged t).retainedVolume (.constant M) xs b := by
  induction F generalizing t xs b with
  | empty | port => simp [tagged,work,retainedVolume,keptRows]
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,ln,rn⟩ := split_exists l.fine.size r.fine.size xs dim
    let ls:=scanBack t x L
    let rs:=scanFrom t x R
    have p : x<t:=old x (by simp)
    have mx : min M x=x:=Int.min_eq_right (by omega)
    have ll : ls.length=l.fine.size:=by simp [ls,scanBack,ln]
    have rl : rs.length=r.fine.size:=by simp [rs,rn]
    have lo : Below (t+1) ls:=back_below t x L (fun u um=>old u (by simp [um]))
    have ro : Below (t+1) rs:=scan_below t x R (fun u um=>old u (by simp [um]))
    have rlo : Below (t+1+l.high.size) rs := by intro u um;have :=ro u um;omega
    simp only [high,Tree.size,Int.natCast_add,Int.cast_ofNat_Int] at clock
    have lcost:=ih (t+1) ls b ll lo (by omega)
    have rcost:=jh (t+1+l.high.size) rs (b+l.fine.size+1) rl rlo (by omega)
    rw [work_split l r s d t L R x ln]
    change 1+ls.count t+rs.count t+l.work (t+1) ls+r.work (t+1+l.high.size) rs=_
    rw [lcost,rcost]
    simp [retainedVolume,tagged,keptRows,Ceilings.constant,mx,←ln,ls,rs,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

#print axioms work_volume
end
end DequeSplit.Fringe.Cut
