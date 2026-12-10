import Geometry.TwoLevelScan

namespace DequeSplit

abbrev Division := Nat→Nat→List Nat

structure Policy (gs : List Span) (N : Nat) (div : Division) : Prop where
  total : ∀b n,(div b n).sum=n
  localParts : ∀b n,b+n≤N→Admissible gs b (div b n)
  point : ∀b,b<N→Uniform gs b 1

namespace Tree

/-- Width of every fine part in every coarse path block. The active pivot
is kept as a fine singleton in its own, exterior coarse block. -/
def parts (div : Division) : Tree→Nat→List (List Nat)
  | .nil,_ => []
  | .node l _ true r,b => (div b l.size++[1]) :: r.parts div (b+l.size+1)
  | .node l _ false r,b => l.parts div b ++ [1::div (b+l.size+1) r.size]

def allPieces (div : Division) : Tree→Nat→Nat
  | .nil,_ => 0
  | .node l _ d r,b =>
    1+(if d then (div b l.size).length else (div (b+l.size+1) r.size).length)+
       l.allPieces div b + r.allPieces div (b+l.size+1)

def offPieces (div : Division) : Tree→Nat→Nat
  | .nil,_ => 0
  | .node l _ true r,b => l.allPieces div b + r.offPieces div (b+l.size+1)
  | .node l _ false r,b => l.offPieces div b + r.allPieces div (b+l.size+1)

theorem pieces_sum (T : Tree) (b : Nat) (div : Division) :
    T.allPieces div b=T.offPieces div b+(T.parts div b).flatten.length := by
  induction T generalizing b with
  | nil => rfl
  | node l s dir r ih jh => cases dir <;> simp [parts,allPieces,offPieces,ih,jh] <;> omega

end Tree

def TierFits (div : Division) (T : Tree) (b : Nat) (d : Tiers) := tierSizes d=T.parts div b

private theorem map_snoc {α β} {f : α→β} {xs : List α} {pre : List β} {z : β} (h : xs.map f=pre++[z]) :
    ∃init last,xs=init++[last] ∧ init.map f=pre ∧ f last=z := by
  have endeq := congrArg List.reverse h
  rw [←List.map_reverse,List.reverse_append] at endeq
  cases eq : xs.reverse with
  | nil => simp [eq] at endeq
  | cons last rest =>
    simp [eq] at endeq
    have orig := congrArg List.reverse eq
    exact ⟨rest.reverse,last,by simpa using orig,by simpa [List.map_reverse] using congrArg List.reverse endeq.2,endeq.1⟩

private theorem single {α} {xs : List α} (len : xs.length=1) : ∃x,xs=[x] := by
  cases xs with
  | nil => simp at len
  | cons a xs => simp at len; exact ⟨a,by simp [len]⟩

theorem fits_left {div l r s b d} (fit : TierFits div (.node l s true r) b d) :
    ∃L x rs,d=(L++[[x]])::rs ∧ sizes L=div b l.size ∧ TierFits div r (b+l.size+1) rs := by
  cases d with
  | nil => simp [TierFits,tierSizes,Tree.parts] at fit
  | cons c d =>
    simp only [TierFits,tierSizes,List.map_cons,Tree.parts,List.cons.injEq] at fit
    obtain ⟨L,cell,rfl,wl,one⟩ := map_snoc fit.1
    obtain ⟨x,rfl⟩ := single one
    exact ⟨L,x,d,rfl,wl,fit.2⟩

theorem fits_right {div l r s b d} (fit : TierFits div (.node l s false r) b d) :
    ∃ls x R,d=ls++[[[x]]++R] ∧ TierFits div l b ls ∧ sizes R=div (b+l.size+1) r.size := by
  obtain ⟨ls,c,rfl,lhs,ws⟩ := map_snoc fit
  cases c with
  | nil => simp [sizes] at ws
  | cons cell R =>
    simp only [sizes,List.map_cons,List.cons.injEq] at ws
    obtain ⟨x,rfl⟩ := single ws.1
    exact ⟨ls,x,R,rfl,lhs,ws.2⟩

theorem Admissible.append {gs b p q} (h : Admissible gs b p) (k : Admissible gs (b+p.sum) q) :
    Admissible gs b (p++q) := by
  induction p generalizing b with
  | nil => simpa using k
  | cons x xs ih =>
    exact ⟨h.1,h.2.1,ih h.2.2 (by simpa [Nat.add_assoc] using k)⟩

theorem Admissible.pos {gs b p} (h : Admissible gs b p) : ∀w∈p,0<w := by
  induction p generalizing b with
  | nil => simp
  | cons x xs ih => intro w m; rcases List.mem_cons.mp m with rfl|m; exact h.1; exact ih h.2.2 _ m

theorem parts_shape {gs N div} (pol : Policy gs N div) (T : Tree) (b : Nat) (limit : b+T.size≤N) :
    (T.parts div b).flatten.sum=T.size ∧ Admissible gs b (T.parts div b).flatten ∧
    ∀c∈T.parts div b,c≠[] := by
  induction T generalizing b with
  | nil => simp [Tree.parts,Tree.size,Admissible]
  | node l s dir r ih jh =>
    simp only [Tree.size] at limit
    have lN : b+l.size≤N := by omega
    have rN : b+l.size+1+r.size≤N := by omega
    have left := ih b lN
    have right := jh (b+l.size+1) rN
    have pivot := pol.point (b+l.size) (by omega)
    cases dir with
    | true =>
      have source : Admissible gs b (div b l.size++[1]) :=
        (pol.localParts _ _ lN).append (by rw [pol.total]; exact ⟨by decide,pivot,trivial⟩)
      refine ⟨?_,source.append (by simpa [pol.total,Nat.add_assoc] using right.2.1),?_⟩
      · simp [Tree.parts,Tree.size,pol.total,right.1]; omega
      · intro c m; rcases List.mem_cons.mp m with rfl|m; simp; exact right.2.2 _ m
    | false =>
      have source : Admissible gs (b+l.size) (1::div (b+l.size+1) r.size) :=
        ⟨by decide,pivot,pol.localParts _ _ rN⟩
      refine ⟨?_,?_,?_⟩
      · simp [Tree.parts,Tree.size,pol.total,left.1,Nat.add_assoc]
      · simp only [Tree.parts,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
        exact left.2.1.append (left.1 ▸ source)
      · intro c m; rcases List.mem_append.mp m with m|m; exact left.2.2 _ m; simp_all

theorem tierFits_up {div T b d} (p : TierFits div T b d) (s cut : Int) : TierFits div T b (tierUp s cut d) := by
  simpa [TierFits] using p

theorem tierFits_down {div T b d} (p : TierFits div T b d) (s cut : Int) : TierFits div T b (tierDown s cut d) := by
  simpa [TierFits] using p

theorem tier_exists {gs N div} (pol : Policy gs N div) (T : Tree) (b : Nat) (xs : List Int)
    (size : xs.length=T.size) : ∃d : Tiers,TierFits div T b d ∧ (raw d).flatten=xs := by
  induction T generalizing xs b with
  | nil => have e : xs=[] := List.length_eq_zero_iff.mp size; exact ⟨[],rfl,by simp [raw,e]⟩
  | node l s dir r ih jh =>
    let L := xs.take l.size
    have ll : L.length=l.size := by simp [L,size,Tree.size]; omega
    have eq := List.take_append_drop l.size xs
    cases tail : xs.drop l.size with
    | nil =>
      have m := congrArg List.length tail
      simp [size,Tree.size] at m; omega
    | cons x R =>
      have orig : L++x::R=xs := by simpa [L,tail] using eq
      have rn : R.length=r.size := by have := congrArg List.length orig; simp [ll,size,Tree.size] at this; omega
      cases dir with
      | true =>
        obtain ⟨d,fit,ed⟩ := jh (b+l.size+1) R rn
        obtain ⟨wk,e⟩ := cut_spec (div b l.size) L (by simp [pol.total,ll])
        refine ⟨(cut (div b l.size) L++[[x]])::d,?_,?_⟩
        · simp [TierFits,tierSizes,sizes] at wk fit ⊢; simp [Tree.parts,wk,fit]
        · unfold raw at ed; simpa [raw,List.append_assoc,e,ed] using orig
      | false =>
        obtain ⟨d,fit,ed⟩ := ih b L ll
        obtain ⟨wk,e⟩ := cut_spec (div (b+l.size+1) r.size) R (by simp [pol.total,rn])
        refine ⟨d++[[x]::cut (div (b+l.size+1) r.size) R],?_,?_⟩
        · simp [TierFits,tierSizes,sizes] at wk fit ⊢; simp [Tree.parts,wk,fit]
        · unfold raw at ed; simpa [raw,List.append_assoc,e,ed] using orig

end DequeSplit
