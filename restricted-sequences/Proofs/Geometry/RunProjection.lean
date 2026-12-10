import Geometry.SplitIncidence
import Geometry.RunTariff

/-! Restricting an actual recursive Greedy split to a consecutive rank span
containing no binary pivot. Its active selected keys always stay in a single
daughter. External probes consume either exterior, while an own pivot is an
exposed end. -/
namespace DequeSplit
open DequeHeights DequeRunTariff

namespace Project
abbrev liveSide (n : Nat) := decide (0<n)

/-- Within this particular component, the selected ranks are exactly its
middle subword. The outer span may extend across boundaries already removed. -/
def Covers (g : Span) (base a n b : Nat) := ∀k, base≤k→k<base+a+n+b →
  (g.holds k ↔ base+a≤k ∧ k<base+a+n)

theorem Narrowed {g base a n b start a' n' b'} (H : Covers g base a n b)
    (left : base≤start) (right : start+a'+n'+b'≤base+a+n+b)
    (match' : ∀k, start≤k→k<start+a'+n'+b' →
      ((base+a≤k ∧ k<base+a+n) ↔ start+a'≤k ∧ k<start+a'+n')) :
    Covers g start a' n' b' := by
  intro k l r
  exact (H k (by omega) (by omega)).trans (match' k l r)

theorem fee_none {g : Span} {row : List Nat} (none : ∀k∈row,¬g.holds k) : rowFee g row=0 := by
  simpa [rowFee,List.filter_eq_nil_iff] using none

private theorem fee_all {g : Span} {row : List Nat} (all : ∀k∈row,g.holds k) : rowFee g row=row.length := by
  unfold rowFee
  rw [List.filter_eq_self.mpr (by intro k hk; simpa using all k hk)]

theorem fee_middle (s : Int) (g : Span) (base : Nat) (A X B : List Int)
    (H : Covers g base A.length X.length B.length) :
    rowFee g (marks s base (A++X++B))=X.count s := by
  rw [marks_append,marks_append,rowFee_append,rowFee_append]
  have front : rowFee g (marks s base A)=0 := by
    apply fee_none
    intro k hk
    obtain ⟨l,r⟩ := marks_range _ _ _ _ hk
    intro yes; have := (H k l (by omega)).mp yes; omega
  have mid : rowFee g (marks s (base+A.length) X)=(marks s (base+A.length) X).length := by
    apply fee_all
    intro k hk
    obtain ⟨l,r⟩ := marks_range _ _ _ _ hk
    exact (H k (by omega) (by omega)).mpr ⟨l,r⟩
  have last : rowFee g (marks s (base+(A++X).length) B)=0 := by
    apply fee_none
    intro k hk
    obtain ⟨l,r⟩ := marks_range _ _ _ _ hk
    simp only [List.length_append] at l r
    intro yes; have := (H k (by omega) (by omega)).mp yes; omega
  rw [front,mid,last,marks_length]; omega

theorem rows_ranks (T : Tree) (xs : List Int) (base : Nat) (size : xs.length=T.size) :
    ∀row∈T.rows xs base, ∀k∈row,base≤k ∧ k<base+T.size := by
  induction T generalizing xs base with
  | nil => simp [Tree.rows]
  | node l s d r ih jh =>
    let L := xs.take l.size
    let x := (xs.drop l.size).headD 0
    let R := xs.drop (l.size+1)
    let ls := scanBack s x L
    let rs := scanFrom s x R
    have dim : xs.length=l.size+1+r.size := size
    have llen : ls.length=l.size := by simp [ls,scanBack,L,Nat.min_eq_left (by omega : l.size≤xs.length)]
    have rlen : rs.length=r.size := by simp [rs,R];omega
    change ∀row∈marks s base (ls++s::rs)::(l.rows ls base++r.rows rs (base+l.size+1)),_
    intro row hr k hk
    rcases List.mem_cons.mp hr with e | rest
    · subst row
      obtain ⟨lo,hi⟩ := marks_range _ _ _ _ hk
      simp only [List.length_append,List.length_cons,llen,rlen] at hi
      exact ⟨lo,by simp only [Tree.size];omega⟩
    · rcases List.mem_append.mp rest with left | right
      · have z := ih ls base llen row left k hk; simp only [Tree.size];omega
      · have z := jh rs (base+l.size+1) rlen row right k hk; simp only [Tree.size];omega

theorem none (T : Tree) (xs : List Int) (base : Nat) (size : xs.length=T.size)
    (g : Span) (no : ∀k,base≤k→k<base+T.size→¬g.holds k) :
    T.runFee xs base g=0 ∧ T.runRows xs base g=0 := by
  have z (row) (m : row∈T.rows xs base) : rowFee g row=0 := by
    apply fee_none; intro k hk
    obtain ⟨lo,hi⟩ := rows_ranks T xs base size row m k hk
    exact no k lo hi
  have total (rs : List (List Nat)) (p : List Nat→Nat) (flat : ∀r∈rs,p r=0) : (rs.map p).sum=0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [flat r (by simp),ih (fun a h=>flat a (by simp [h]))]
  exact ⟨total _ _ z,total _ _ (by intro row m; simp [rowHit,z row m])⟩

theorem bills (l r : Tree) (s : Int) (dir : Bool) (L R : List Int) (x : Int) (base : Nat) (g : Span)
    (len : L.length=l.size) :
    let ls := scanBack s x L
    let rs := scanFrom s x R
    let f := rowFee g (marks s base (ls++s::rs))
    (Tree.node l s dir r).runFee (L++x::R) base g =
      f+l.runFee ls base g+r.runFee rs (base+l.size+1) g ∧
    (Tree.node l s dir r).runRows (L++x::R) base g =
      productive f+l.runRows ls base g+r.runRows rs (base+l.size+1) g := by
  simp [Tree.runFee,Tree.runRows,Tree.rows_split l r s dir L R x base len,rowHit,productive,Nat.add_assoc]

theorem freshChild {T : Tree} {s : Int} {old new : List Int}
    (f : ∀v∈old,v<s) (hi : ∀t∈T.times,s<t) (inherits : ∀v∈new,v=s ∨ v∈old) : T.Fresh new := by
  intro t m v k
  exact (inherits v k).elim (fun e=>e ▸ hi t m) (fun h=>Int.lt_trans (f v h) (hi t m))

theorem fresh_forward {T : Tree} {s x : Int} {old : List Int}
    (f : ∀v∈old,v<s) (hi : ∀t∈T.times,s<t) : T.Fresh (scanFrom s x old) :=
  freshChild f hi (fun _ h=>scan_mem _ _ _ h)

theorem fresh_back {T : Tree} {s x : Int} {old : List Int}
    (f : ∀v∈old,v<s) (hi : ∀t∈T.times,s<t) : T.Fresh (scanBack s x old) := by
  apply freshChild f hi
  intro v m
  simpa using scan_mem s x old.reverse (List.mem_reverse.mp m)

theorem splitAt (xs : List Int) (i : Nat) (hi : i<xs.length) :
    ∃ a x b, xs=a++x::b ∧ a.length=i := by
  let a := xs.take i
  have pos : 0<(xs.drop i).length := by simp;omega
  cases e : xs.drop i with
  | nil => simp [e] at pos
  | cons x b =>
    exact ⟨a,x,b,by simp [a,←e],
      by simp [a,Nat.min_eq_left (by omega : i≤xs.length)]⟩

theorem branch_left {g : Span} {l r : Tree} {d : Bool} {s : Int} {base : Nat}
    (clear : ∀k∈(Tree.node l s d r).branchRanks base,¬g.holds k) :
    ∀k∈l.branchRanks base,¬g.holds k := by
  intro k m; apply clear k; simp [Tree.branchRanks,m]

theorem branch_right {g : Span} {l r : Tree} {d : Bool} {s : Int} {base : Nat}
    (clear : ∀k∈(Tree.node l s d r).branchRanks base,¬g.holds k) :
    ∀k∈r.branchRanks (base+l.size+1),¬g.holds k := by
  intro k m; apply clear k; simp [Tree.branchRanks,m]

theorem only_child {g : Span} {l r : Tree} {d : Bool} {s : Int} {base : Nat}
    (clear : ∀k∈(Tree.node l s d r).branchRanks base,¬g.holds k) (own : g.holds (base+l.size)) :
    l.size=0 ∨ r.size=0 := by
  by_cases left : 0<l.size
  · by_cases right : 0<r.size
    · exact False.elim (clear _ (by simp [Tree.branchRanks,left,right]) own)
    · exact Or.inr (by omega)
  · exact Or.inl (by omega)

end Project
end DequeSplit

namespace DequeSplit.Project
open DequeHeights DequeRunTariff

def Paid (T : Tree) (base : Nat) (g : Span) (A X B : List Int) :=
  summary (liveSide A.length) (liveSide B.length) X (T.runFee (A++X++B) base g) (T.runRows (A++X++B) base g)

def Ready (T : Tree) := ∀(base : Nat) (g : Span) (A X B : List Int),
  A.length+X.length+B.length=T.size → Covers g base A.length X.length B.length →
  (∀k∈T.branchRanks base,¬g.holds k) → T.ordered → T.Fresh (A++X++B) → Paid T base g A X B

private theorem pass_before (l r : Tree) (s : Int) (dir : Bool) (base : Nat) (g : Span)
    (L : List Int) (x : Int) (E X B : List Int) (nz : X≠[]) (len : L.length=l.size)
    (nr : E.length+X.length+B.length=r.size)
    (H : Covers g base (L++x::E).length X.length B.length)
    (no : ∀k∈(Tree.node l s dir r).branchRanks base,¬g.holds k)
    (ord : (Tree.node l s dir r).ordered) (fresh : (Tree.node l s dir r).Fresh ((L++x::E)++X++B))
    (rec : Ready r) : Paid (.node l s dir r) base g (L++x::E) X B := by
  let cut := E.foldl max x
  let Q := scanBack s x L
  let A' := scanFrom s x E
  let M' := scanFrom s cut X
  let B' := scanFrom s (X.foldl max cut) B
  let start := base+l.size+1
  have widths : Q.length=L.length ∧ A'.length=E.length ∧ M'.length=X.length ∧ B'.length=B.length := by
    simp [Q,A',M',B',scanBack]
  have stepR : scanFrom s x (E++X++B)=A'++M'++B' := by simp [A',M',B',cut,scan_append]
  have old := fresh s (by simp [Tree.times])
  have mFresh : ∀v∈X,v<s := by intro v hv; apply old; simp [hv]
  have rFresh : ∀v∈E++X++B,v<s := by intro v hv; apply old; simpa [List.append_assoc] using List.mem_append_right L (List.mem_cons_of_mem x hv)
  have H' : Covers g start A'.length M'.length B'.length := by
    apply Narrowed H
    · dsimp [start]; omega
    · simp only [start,List.length_append,List.length_cons];omega
    · intro k lo hi; simp only [start,List.length_append,List.length_cons];omega
  have fc : r.Fresh (A'++M'++B') := stepR ▸ fresh_forward rFresh (fun t m=>ord.1 t (List.mem_append_right _ m))
  have next := rec start g A' M' B' (by omega) H' (branch_right no) ord.2.2 fc
  have oldEq : ((L++x::E)++X++B)=L++x::(E++X++B) := by simp [List.append_assoc]
  have out := none l Q base (by omega) g (by
    intro k lo hi yes
    have hh := H k lo (by simp only [List.length_append,List.length_cons];omega)
    have := hh.mp yes; simp only [List.length_append,List.length_cons] at this;omega)
  have first : rowFee g (marks s base (Q++s::(A'++M'++B')))=M'.count s := by
    have alt : Covers g base (Q++s::A').length M'.length B'.length := by
      simpa only [List.length_append,List.length_cons,widths.1,widths.2.1,widths.2.2.1,widths.2.2.2] using H
    simpa [List.append_assoc] using fee_middle s g base (Q++s::A') M' B' alt
  have tail : summary (liveSide (L++x::E).length) (liveSide B.length) M'
      (r.runFee (A'++M'++B') start g) (r.runRows (A'++M'++B') start g) :=
    relax (by simp;omega) (by rw [widths.2.2.2];simp) next
  have st := cons (l:=liveSide (L++x::E).length) (r:=liveSide B.length) (s:=s)
    (e:=.peek false cut) (by change decide (0<(L++x::E).length)=true; simp;omega) mFresh nz tail
  have bd := bills l r s dir L (E++X++B) x base g len
  dsimp only at bd
  rw [stepR] at bd
  change _=rowFee g (marks s base (Q++s::(A'++M'++B')))+l.runFee Q base g+_ ∧
    _=productive (rowFee g (marks s base (Q++s::(A'++M'++B'))))+l.runRows Q base g+_ at bd
  rw [first,out.1,out.2,Nat.add_zero,Nat.add_zero] at bd
  unfold Paid
  rw [oldEq,bd.1,bd.2]
  exact st

end DequeSplit.Project

namespace DequeSplit.Project
open DequeHeights DequeRunTariff

private theorem pass_after (l r : Tree) (s : Int) (dir : Bool) (base : Nat) (g : Span)
    (A X E : List Int) (x : Int) (R : List Int) (nz : X≠[])
    (nl : A.length+X.length+E.length=l.size) (nr : R.length=r.size)
    (H : Covers g base A.length X.length (E++x::R).length)
    (no : ∀k∈(Tree.node l s dir r).branchRanks base,¬g.holds k)
    (ord : (Tree.node l s dir r).ordered) (fresh : (Tree.node l s dir r).Fresh (A++X++(E++x::R)))
    (rec : Ready l) : Paid (.node l s dir r) base g A X (E++x::R) := by
  let cut := E.reverse.foldl max x
  let Q := scanFrom s x R
  let B' := scanBack s x E
  let M' := scanBack s cut X
  let A' := scanBack s (X.reverse.foldl max cut) A
  have widths : Q.length=R.length ∧ A'.length=A.length ∧ M'.length=X.length ∧ B'.length=E.length := by
    simp [Q,A',M',B',scanBack]
  have stepL : scanBack s x (A++X++E)=A'++M'++B' := by simp [A',M',B',cut,scanBack,scan_append,List.append_assoc]
  have old := fresh s (by simp [Tree.times])
  have mFresh : ∀v∈X,v<s := by intro v hv; apply old; simp [hv]
  have lFresh : ∀v∈A++X++E,v<s := by
    intro v hv; apply old; simpa [List.append_assoc] using List.mem_append_left (x::R) hv
  have H' : Covers g base A'.length M'.length B'.length := by
    apply Narrowed H
    · omega
    · simp only [List.length_append,List.length_cons];omega
    · intro k lo hi; omega
  have fc : l.Fresh (A'++M'++B') := stepL ▸ fresh_back lFresh (fun t m=>ord.1 t (List.mem_append_left _ m))
  have next := rec base g A' M' B' (by omega) H' (branch_left no) ord.2.1 fc
  have oldEq : A++X++(E++x::R)=(A++X++E)++x::R := by simp [List.append_assoc]
  have out := none r Q (base+l.size+1) (by omega) g (by
    intro k lo hi yes
    have hh := H k (by omega) (by simp only [List.length_append,List.length_cons];omega)
    have := hh.mp yes;omega)
  have first : rowFee g (marks s base ((A'++M'++B')++s::Q))=M'.count s := by
    have alt : Covers g base A'.length M'.length (B'++s::Q).length := by
      simpa only [List.length_append,List.length_cons,widths.1,widths.2.1,widths.2.2.1,widths.2.2.2] using H
    simpa [List.append_assoc] using fee_middle s g base A' M' (B'++s::Q) alt
  have tail : summary (liveSide A.length) (liveSide (E++x::R).length) M'
      (l.runFee (A'++M'++B') base g) (l.runRows (A'++M'++B') base g) :=
    relax (by rw [widths.2.1];simp) (by simp;omega) next
  have st := cons (l:=liveSide A.length) (r:=liveSide (E++x::R).length) (s:=s)
    (e:=.peek true cut) (by change decide (0<(E++x::R).length)=true;simp;omega) mFresh nz tail
  have len : (A++X++E).length=l.size := by simpa [Nat.add_assoc] using nl
  have bd := bills l r s dir (A++X++E) R x base g len
  dsimp only at bd
  rw [stepL] at bd
  change _=rowFee g (marks s base ((A'++M'++B')++s::Q))+_+r.runFee Q (base+l.size+1) g ∧
    _=productive (rowFee g (marks s base ((A'++M'++B')++s::Q)))+_+r.runRows Q (base+l.size+1) g at bd
  rw [first,out.1,out.2,Nat.add_zero,Nat.add_zero] at bd
  unfold Paid
  rw [oldEq,bd.1,bd.2]
  simpa [M',scanBack,Move.fee,DequeRunTariff.flip] using st

end DequeSplit.Project

namespace DequeSplit.Project
open DequeHeights DequeRunTariff

@[simp] private theorem nil_fee (xs : List Int) (base : Nat) (g : Span) : Tree.nil.runFee xs base g=0 := rfl
@[simp] private theorem nil_rows (xs : List Int) (base : Nat) (g : Span) : Tree.nil.runRows xs base g=0 := rfl
@[simp] private theorem side_zero : liveSide 0=false := rfl

private theorem own_left (r : Tree) (s : Int) (dir : Bool) (base : Nat) (g : Span)
    (x : Int) (M B : List Int) (nr : M.length+B.length=r.size)
    (H : Covers g base 0 (x::M).length B.length)
    (no : ∀k∈(Tree.node .nil s dir r).branchRanks base,¬g.holds k)
    (ord : (Tree.node .nil s dir r).ordered) (fresh : (Tree.node .nil s dir r).Fresh ((x::M)++B))
    (rec : Ready r) : Paid (.node .nil s dir r) base g [] (x::M) B := by
  let M' := scanFrom s x M
  let B' := scanFrom s (M.foldl max x) B
  have widths : M'.length=M.length ∧ B'.length=B.length := by simp [M',B']
  have stepR : scanFrom s x (M++B)=M'++B' := scan_append .. 
  have old := fresh s (by simp [Tree.times])
  have mFresh : ∀v∈x::M,v<s := fun _ m=>old _ (List.mem_append_left _ m)
  have rFresh : ∀v∈M++B,v<s := fun _ m=>old _ (List.mem_cons_of_mem _ m)
  have H' : Covers g (base+1) 0 M'.length B'.length := by
    apply Narrowed H
    · omega
    · simp only [List.length_cons];omega
    · intro k lo hi;simp only [List.length_cons];omega
  have fc : r.Fresh (M'++B') := stepR ▸ fresh_forward rFresh (fun t m=>ord.1 t (List.mem_append_right _ m))
  have next := rec (base+1) g [] M' B' (by simp;omega) H' (by simpa [Tree.size] using branch_right no) ord.2.2 (by simpa using fc)
  have first : rowFee g (marks s base (s::(M'++B')))=1+M'.count s := by
    have alt : Covers g base 0 (s::M').length B'.length := by simpa [widths.1,widths.2] using H
    simpa [Nat.add_comm] using fee_middle s g base [] (s::M') B' alt
  have tail : summary false (liveSide B.length) M'
      (r.runFee (M'++B') (base+1) g) (r.runRows (M'++B') (base+1) g) := by
    simpa [Paid,widths.2] using next
  have stp : (Move.pop false x).step s (x::M)=M' := by
    simp [Move.step,DequeUnderBoth.step,DequeUnderAbs.step,M']
  have move := cons (l:=false) (r:=liveSide B.length) (s:=s) (e:=.pop false x) (v:=r.runFee (M'++B') (base+1) g) (q:=r.runRows (M'++B') (base+1) g)
    rfl mFresh (by simp) (by rw [stp];exact tail)
  have bd := bills .nil r s dir [] (M++B) x base g rfl
  simp only [Tree.size,nil_fee,nil_rows,List.nil_append,scanBack,List.reverse_nil,scanFrom,Nat.add_zero,stepR] at bd
  rw [first] at bd
  unfold Paid
  simpa only [List.nil_append,List.cons_append,bd.1,bd.2,List.length_nil,side_zero] using
    (show summary false (liveSide B.length) (x::M)
      ((1+M'.count s)+r.runFee (M'++B') (base+1) g)
      (productive (1+M'.count s)+r.runRows (M'++B') (base+1) g) from by
        simpa [Move.fee,DequeUnderBoth.price,DequeUnderAbs.price,M'] using move)

private theorem own_right (l : Tree) (s : Int) (dir : Bool) (base : Nat) (g : Span)
    (A M : List Int) (x : Int) (nl : A.length+M.length=l.size)
    (H : Covers g base A.length (M++[x]).length 0)
    (no : ∀k∈(Tree.node l s dir .nil).branchRanks base,¬g.holds k)
    (ord : (Tree.node l s dir .nil).ordered) (fresh : (Tree.node l s dir .nil).Fresh (A++(M++[x])))
    (rec : Ready l) : Paid (.node l s dir .nil) base g A (M++[x]) [] := by
  let M' := scanBack s x M
  let A' := scanBack s (M.reverse.foldl max x) A
  have widths : M'.length=M.length ∧ A'.length=A.length := by simp [M',A',scanBack]
  have stepL : scanBack s x (A++M)=A'++M' := by simp [A',M',scanBack,scan_append]
  have old := fresh s (by simp [Tree.times])
  have mFresh : ∀v∈M++[x],v<s := fun _ m=>old _ (List.mem_append_right _ m)
  have lFresh : ∀v∈A++M,v<s := by intro v m;apply old;simpa [List.append_assoc] using List.mem_append_left [x] m
  have H' : Covers g base A'.length M'.length 0 := by
    apply Narrowed H
    · omega
    · simp only [List.length_append,List.length_cons,List.length_nil];omega
    · intro k lo hi;simp only [List.length_append,List.length_cons,List.length_nil] at *;omega
  have fc : l.Fresh (A'++M') := stepL ▸ fresh_back lFresh (fun t m=>ord.1 t (List.mem_append_left _ m))
  have next := rec base g A' M' [] (by simp;omega) H' (branch_left no) ord.2.1 (by simpa using fc)
  have first : rowFee g (marks s base ((A'++M')++[s]))=1+M'.count s := by
    have alt : Covers g base A'.length (M'++[s]).length 0 := by simpa [widths.1,widths.2] using H
    simpa [List.append_assoc,Nat.add_comm] using fee_middle s g base A' (M'++[s]) [] alt
  have tail : summary (liveSide A.length) false M'
      (l.runFee (A'++M') base g) (l.runRows (A'++M') base g) := by
    simpa [Paid,widths.2] using next
  have stp : (Move.pop true x).step s (M++[x])=M' := by
    simp [Move.step,DequeUnderBoth.step,DequeUnderAbs.step,M',scanBack]
  have fee : (Move.pop true x).fee s (M++[x])=1+M'.count s := by
    simp [Move.fee,DequeUnderBoth.price,DequeUnderAbs.price,M',scanBack]
  have move := cons (l:=liveSide A.length) (r:=false) (s:=s) (e:=.pop true x)
    (v:=l.runFee (A'++M') base g) (q:=l.runRows (A'++M') base g) rfl mFresh (by simp) (by rw [stp];exact tail)
  rw [fee] at move
  have bd := bills l .nil s dir (A++M) [] x base g (by simpa using nl)
  simp only [nil_fee,nil_rows,scanFrom,Nat.add_zero,stepL] at bd
  rw [first] at bd
  unfold Paid
  rw [List.append_nil,←List.append_assoc]
  simpa only [bd.1,bd.2,List.length_nil,side_zero] using move

end DequeSplit.Project

namespace DequeSplit.Project
open DequeRunTariff

theorem nil_from_size (T : Tree) (e : T.size=0) : T=.nil := by
  cases T with
  | nil => rfl
  | node l s d r => simp only [Tree.size] at e;omega

theorem ready (T : Tree) : Ready T := by
  induction T with
  | nil =>
    intro base g A X B _ _ _ _ _
    exact empty .. 
  | node l s dir r left right =>
    intro base g A X B dim H no ord fresh
    have dims : A.length+X.length+B.length=l.size+1+r.size := dim
    by_cases xnil : X=[]
    · subst X
      have all := none (.node l s dir r) (A++[]++B) base (by simpa [Nat.add_assoc] using dim) g (by
        intro k lo hi yes
        have up : k<base+A.length+0+B.length := by simp; rw [←dim] at hi; simp at hi;omega
        have hit := (H k lo up).mp yes
        simp at hit;omega)
      unfold Paid
      rw [all.1,all.2]
      exact empty .. 
    · by_cases before : l.size<A.length
      · obtain ⟨L,x,E,ha,len⟩ := splitAt A l.size before
        subst A
        apply pass_before l r s dir base g L x E X B xnil len _ H no ord fresh right
        simp only [List.length_append,List.length_cons] at dims;omega
      · by_cases after : A.length+X.length≤l.size
        · let i := l.size-(A.length+X.length)
          have ib : i<B.length := by dsimp [i];omega
          obtain ⟨E,x,R,hb,len⟩ := splitAt B i ib
          subst B
          dsimp [i] at len
          simp only [List.length_append,List.length_cons] at dims
          exact pass_after l r s dir base g A X E x R xnil (by omega) (by omega) H no ord fresh left
        · have inside : g.holds (base+l.size) :=
            (H _ (by omega) (by omega)).mpr ⟨by omega,by omega⟩
          rcases only_child no inside with ln | rn
          · have gone := nil_from_size l ln
            subst l
            change ¬0<A.length at before
            have an : A=[] := List.length_eq_zero_iff.mp (by omega)
            subst A
            cases X with
            | nil => contradiction
            | cons x M =>
              apply own_left r s dir base g x M B _ H no ord (by simpa using fresh) right
              simp only [List.length_nil,List.length_cons,Tree.size] at dims;omega
          · have gone := nil_from_size r rn
            subst r
            have bn : B=[] := List.length_eq_zero_iff.mp (by change _=_ at dims; simp only [Tree.size] at dims;omega)
            subst B
            have pres : 0<X.length := List.length_pos_iff.mpr xnil
            obtain ⟨M,x,Z,hx,w⟩ := splitAt X (X.length-1) (by omega)
            have zn : Z=[] := List.length_eq_zero_iff.mp (by have := congrArg List.length hx;simp at this;omega)
            subst Z
            subst X
            apply own_right l s dir base g A M x _ H no ord (by simpa using fresh) left
            simp only [Tree.size,List.length_nil,List.length_cons,List.length_append] at dims;omega

end DequeSplit.Project

namespace DequeSplit.Tree
open DequeRunTariff

def runCoefficient : Nat := C+2

/-- Expanding one fixed contiguous run that contains no binary pivot costs its
initial length plus a constant per productive row, from arbitrary heights. -/
theorem run_expansion (T : Tree) (xs : List Int) (base : Nat) (g : Span)
    (dim : xs.length=T.size) (ordered : T.ordered) (fresh : T.Fresh xs)
    (left : base≤g.lo) (right : g.hi≤base+T.size)
    (clear : ∀k∈T.branchRanks base,¬g.holds k) :
    T.runFee xs base g≤runCoefficient*((g.hi-g.lo)+T.runRows xs base g) := by
  by_cases disjoint : g.hi≤g.lo
  · have zero := Project.none T xs base dim g (by intro k lo hi yes;obtain ⟨a,b⟩:=yes;omega)
    rw [zero.1];omega
  · let a := g.lo-base
    let n := g.hi-g.lo
    let A := xs.take a
    let X := (xs.drop a).take n
    let B := (xs.drop a).drop n
    have lenA : A.length=a := by simp [A,Nat.min_eq_left (by dsimp [a];omega : a≤xs.length)]
    have bound : n≤(xs.drop a).length := by simp [a,n];omega
    have lenX : X.length=n := by simp only [X,List.length_take,Nat.min_eq_left bound]
    have orig : A++X++B=xs := by simp only [A,X,B,List.append_assoc,List.take_append_drop]
    have size : A.length+X.length+B.length=T.size := by
      have := congrArg List.length orig
      simp only [List.length_append] at this;omega
    have G : Project.Covers g base A.length X.length B.length := by
      intro k lo hi;unfold Span.holds;dsimp [a] at lenA;dsimp [n] at lenX;omega
    have pay := Project.ready T base g A X B size G clear ordered (orig ▸ fresh)
    have b := budget pay
    change T.runFee (A++X++B) base g≤(C+2)*(X.length+T.runRows (A++X++B) base g) at b
    rw [orig,lenX] at b
    exact b

end DequeSplit.Tree
