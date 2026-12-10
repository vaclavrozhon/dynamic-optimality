import Geometry.TraversalForkTiles

/-! A generalized physical split execution restricted to a fixed spatial
partition. Terminal subtrees keep their actual inherited profiles,
charged with coefficient one. -/
namespace DequeSplit
open DequeHeights

def Tree.genGroupCost (T : Tree) (C : Ceilings) (xs : List Int) (b : Nat) (gs : List Span) :=
  ((T.genRows C xs b).map (contacts gs)).sum

theorem Tree.genGroupCost_split (l r : Tree) (s : Int) (d : Bool) (C : Ceilings)
    (L R : List Int) (x : Int) (b : Nat) (gs : List Span) (n : L.length=l.size) :
    (node l s d r).genGroupCost C (L++x::R) b gs =
    let p := b+l.size
    let ls := scanBack s (min (C.left p) x) L
    let rs := scanFrom s (min (C.right p) x) R
    contacts gs (marks s b (ls++s::rs))+
      l.genGroupCost C ls b gs+r.genGroupCost C rs (p+1) gs := by
  simp [genGroupCost,genRows_split _ _ _ _ _ _ _ _ _ n,Nat.add_assoc]

namespace Fringe.Cut

def atomInside : Cut → Ceilings → List Int → Nat → List Span → Nat
  | .empty,_,_,_,_ => 0
  | .port l s d r,C,xs,b,gs => (Tree.node l s d r).genGroupCost C xs b gs
  | .node l s _ r,C,xs,b,gs =>
    let p := b+l.fine.size
    let x := (xs.drop l.fine.size).headD 0
    let ls := scanBack s (min (C.left p) x) (xs.take l.fine.size)
    let rs := scanFrom s (min (C.right p) x) (xs.drop (l.fine.size+1))
    l.atomInside C ls b gs + r.atomInside C rs (p+1) gs

theorem atomInside_node (l r : Cut) (s x : Int) (d : Bool) (C : Ceilings)
    (L R : List Int) (b : Nat) (gs : List Span) (n : L.length=l.fine.size) :
    (node l s d r).atomInside C (L++x::R) b gs =
    let p := b+l.fine.size
    l.atomInside C (scanBack s (min (C.left p) x) L) b gs +
    r.atomInside C (scanFrom s (min (C.right p) x) R) (p+1) gs := by
  simp [atomInside,←n]

private theorem contact_one {gs N div} (pol : Policy gs N div) (p : Nat) (fit : p<N) :
    contacts gs [p] ≤ 1 := by
  have q := contacts_uniform gs p 1 [p] (pol.point p fit)
    (by intro k m; simp only [List.mem_singleton] at m; omega)
  simpa using q

private theorem row_pieces {gs N div} (pol : Policy gs N div) (s : Int)
    (L R : List Int) (b p : Nat) (atP : b+L.length=p) (fit : p<N) :
    contacts gs (marks s b (L++s::R)) ≤
      contacts gs (marks s b L) + 1 + contacts gs (marks s (p+1) R) := by
  rw [marks_append,atP]
  simp only [marks,ite_true]
  have o := contact_one pol p fit
  have a := contacts_append gs [p] (marks s (p+1) R)
  have k := contacts_append gs (marks s b L) (p::marks s (p+1) R)
  change contacts gs (p::marks s (p+1) R) ≤ contacts gs [p]+_ at a
  omega

noncomputable def tileBank (F : Cut) (div : Division) (b : Nat) (xs : List Int) :=
  bank (DequeSplit.coarse (F.tiles div b xs))

private theorem bank_node (div : Division) (l r : Cut) (s x : Int) (d : Bool) (b : Nat)
    (L R : List Int) (nl : L.length=l.fine.size) :
    l.tileBank div b L+r.tileBank div (b+l.fine.size+1) R ≤
      (node l s d r).tileBank div b (L++x::R) := by
  simp only [tileBank,tiles_node _ _ _ _ _ _ _ _ _ nl,DequeSplit.coarse,
    List.map_append,List.map_cons,bank_append,bank_cons]
  omega

/-- One true two-level contraction with a literal generalized upper
execution and an unmultiplied sum of all internal incidences. -/
theorem atom_cut_coarse {gs N div} (pol : Policy gs N div) (F : Cut) (C : Ceilings)
    (xs : List Int) (b i : Nat) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N)
    (ord : F.fine.ordered) (fresh : F.fine.Fresh xs) :
    ∃E : Ceilings, F.fine.genGroupCost C xs b gs ≤ F.atomInside C xs b gs +
      F.tileBank div b xs + 2*F.coarse.genCost E (tops (F.parts xs)) i := by
  induction F generalizing xs b i with
  | empty => exact ⟨C,by simp [fine,Tree.genGroupCost,Tree.genRows]⟩
  | port l s d r => exact ⟨C,by simp only [fine, atomInside]; omega⟩
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions xs _ _ n
    have old := fresh s (by simp [fine,Tree.times])
    have fl : ∀v∈L,v<s := fun v m=>old v (by simp [m])
    have fr : ∀v∈R,v<s := fun v m=>old v (by simp [m])
    have hl : ∀t∈l.fine.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have hr : ∀t∈r.fine.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    let p := b+l.fine.size
    let q := i+l.coarse.size
    have limit : b+(l.fine.size+1+r.fine.size)≤N := valid
    have vl : b+l.fine.size≤N := by omega
    have vr : p+1+r.fine.size≤N := by dsimp [p]; omega
    let lo := min (C.left p) x
    let ro := min (C.right p) x
    let ls := scanBack s lo L
    let rs := scanFrom s ro R
    have nls : ls.length=l.fine.size := by simpa [ls,scanBack] using nl
    have nrs : rs.length=r.fine.size := by simpa [rs] using nr
    obtain ⟨CL,left⟩ := ih ls b i nls vl ord.2.1 (after_fresh_back fl hl)
    obtain ⟨CR,right⟩ := jh rs (p+1) (q+1) nrs vr ord.2.2 (after_fresh fr hr)
    let E := joinCeilings q lo ro CL CR
    let X := tops (l.parts L)
    let Y := tops (r.parts R)
    have nX : X.length=l.coarse.size := by
      simpa [X,tops,sizes] using congrArg List.length (parts_spec nl).1
    have lco : tops (l.parts ls)=scanBack s lo X := by
      rw [show ls=scanBack s lo L from rfl,parts_after_down l s lo L nl,
        tops_down _ _ _ (parts_non nl) (by rwa [(parts_spec nl).2])]; rfl
    have rco : tops (r.parts rs)=scanFrom s ro Y := by
      rw [show rs=scanFrom s ro R from rfl,parts_after_up r s ro R nr,
        tops_up _ _ _ (parts_non nr) (by rwa [(parts_spec nr).2])]
    have cel : l.coarse.genCost CL (scanBack s lo X) i = l.coarse.genCost E (scanBack s lo X) i := by
      apply genCost_congr
      intro k _ hi
      simp [E,joinCeilings,show k<q from hi]
    have cer : r.coarse.genCost CR (scanFrom s ro Y) (q+1) = r.coarse.genCost E (scanFrom s ro Y) (q+1) := by
      apply genCost_congr
      intro k low _
      simp [E,joinCeilings,show ¬k<q by omega,show q<k by omega]
    rw [lco,cel] at left
    rw [rco,cer] at right
    have el : min (E.left q) x=lo := by simp [E,joinCeilings,lo,Int.min_assoc]
    have er : min (E.right q) x=ro := by simp [E,joinCeilings,ro,Int.min_assoc]
    have initial := bank_node div l r s x d b L R nl
    have feesL := tiled_down_fee pol l b L s lo nl vl fl
    have feesR := tiled_up_fee pol r (p+1) R s ro nr vr fr
    change contacts gs (marks s b ls)+l.tileBank div b ls≤l.tileBank div b L+
      2*(scanBack s lo X).count s at feesL
    change contacts gs (marks s (p+1) rs)+r.tileBank div (p+1) rs≤r.tileBank div (p+1) R+
      2*(scanFrom s ro Y).count s at feesR
    have parts := row_pieces pol s ls rs b p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have top : tops ((node l s d r).parts (L++x::R))=X++x::Y := by
      rw [parts_node _ _ _ _ _ _ _ nl nr]; simp [X,Y,tops,top_singleton]
    refine ⟨E,?_⟩
    rw [fine,Tree.genGroupCost_split _ _ _ _ _ _ _ _ _ _ nl,atomInside_node _ _ _ _ _ _ _ _ _ _ nl,
      top,coarse, Tree.genCost_split _ _ _ _ _ _ _ _ _ nX]
    dsimp only
    change contacts gs (marks s b (ls++s::rs)) + l.fine.genGroupCost C ls b gs +
      r.fine.genGroupCost C rs (p+1) gs ≤ l.atomInside C ls b gs+r.atomInside C rs (p+1) gs +
      (node l s d r).tileBank div b (L++x::R) + 2*(1+(scanBack s (min (E.left q) x) X).count s+
        (scanFrom s (min (E.right q) x) Y).count s + l.coarse.genCost E (scanBack s (min (E.left q) x) X) i+
        r.coarse.genCost E (scanFrom s (min (E.right q) x) Y) (q+1))
    rw [el,er]
    change l.tileBank div b L+r.tileBank div (p+1) R≤_ at initial
    omega

theorem atom_cut_high {gs N div} (pol : Policy gs N div) (F : Cut) (C : Ceilings)
    (xs : List Int) (b h : Nat) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N)
    (ord : F.fine.ordered) (fresh : F.fine.Fresh xs) :
    ∃E : Ceilings, F.fine.genGroupCost C xs b gs ≤ F.atomInside C xs b gs +
      F.tileBank div b xs + 6*F.high.genCost E (tops (F.owned (tops (F.parts xs)))) h + 2*F.ports := by
  obtain ⟨D,cost⟩ := atom_cut_coarse pol F C xs b 0 n valid ord fresh
  have dim : (tops (F.parts xs)).length=F.coarse.size := by
    simpa [tops,sizes] using congrArg List.length (parts_spec n).1
  obtain ⟨E, lift⟩ := gen_lift_high F D (tops (F.parts xs)) 0 h dim (coarse_ordered F ord)
    (coarse_fresh F xs n fresh)
  exact ⟨E,by omega⟩

end Fringe.Cut
end DequeSplit
