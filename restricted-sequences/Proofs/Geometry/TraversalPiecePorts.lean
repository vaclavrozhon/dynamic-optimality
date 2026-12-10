import Geometry.TraversalRetainedSupport
import Geometry.TraversalSizePrune

/-! Rows on the ancestor-closed retained top, charged once per original
singleton or inactive child subtree. Each inactive subtree projects to
its current attained maximum; no internal activity is billed. -/
namespace DequeSplit.Fringe.Cut
open DequeSplit DequeHeights

private theorem admissible_split {gs : List Span} (l r : List Nat) (b : Nat)
    (h : Admissible gs b (l++r)) : Admissible gs b l ∧ Admissible gs (b+l.sum) r := by
  induction l generalizing b with
  | nil => exact ⟨trivial,by simpa using h⟩
  | cons w l ih =>
    obtain ⟨ll,rr⟩:=ih (b+w) h.2.2
    exact ⟨⟨h.1,h.2.1,ll⟩,by simpa [Nat.add_assoc] using rr⟩

def retainedContacts (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (gs : List Span) :=
  ((F.keptRows C xs b).map (contacts gs)).sum

theorem contacts_lift_coarse (gs : List Span) (F : Cut) (C : Ceilings) (xs : List Int) (b i : Nat)
    (dim : xs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh xs)
    (adm : Admissible gs b F.widths) :
    ∃ E : Ceilings, F.retainedContacts C xs b gs ≤ F.coarse.genCost E (tops (F.parts xs)) i := by
  induction F generalizing xs b i with
  | empty | port => exact ⟨C,Nat.zero_le _⟩
  | node l s d r il ir =>
    obtain ⟨L,x,R,rfl,nl,nr⟩:=dimensions xs _ _ dim
    have old:=fresh s (by simp [fine,Tree.times])
    have fl : ∀v∈L,v<s := fun v m=>old v (by simp [m])
    have fr : ∀v∈R,v<s := fun v m=>old v (by simp [m])
    have hl : ∀t∈l.fine.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have hr : ∀t∈r.fine.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    let p:=b+l.fine.size
    let q:=i+l.coarse.size
    let lo:=min (C.left p) x
    let ro:=min (C.right p) x
    let ls:=scanBack s lo L
    let rs:=scanFrom s ro R
    have nls : ls.length=l.fine.size := by simpa [ls,scanBack] using nl
    have nrs : rs.length=r.fine.size := by simpa [rs] using nr
    obtain ⟨al,remain⟩:=admissible_split l.widths (1::r.widths) b adm
    have ar : Admissible gs (p+1) r.widths:=by simpa [p] using remain.2.2
    obtain ⟨cl,bl⟩:=il ls b i nls ord.2.1 (after_fresh_back fl hl) al
    obtain ⟨cr,br⟩:=ir rs (p+1) (q+1) nrs ord.2.2 (after_fresh fr hr) ar
    let E:=joinCeilings q lo ro cl cr
    let X:=tops (l.parts L)
    let Y:=tops (r.parts R)
    have nX : X.length=l.coarse.size := by
      simpa [X,tops,sizes] using congrArg List.length (parts_spec nl).1
    have lco : tops (l.parts ls)=scanBack s lo X := by
      rw [show ls=scanBack s lo L from rfl,parts_after_down l s lo L nl,
        tops_down _ _ _ (parts_non nl) (by rwa [(parts_spec nl).2])];rfl
    have rco : tops (r.parts rs)=scanFrom s ro Y := by
      rw [show rs=scanFrom s ro R from rfl,parts_after_up r s ro R nr,
        tops_up _ _ _ (parts_non nr) (by rwa [(parts_spec nr).2])]
    have cel : l.coarse.genCost cl (scanBack s lo X) i=l.coarse.genCost E (scanBack s lo X) i:=by
      apply genCost_congr; intro k _ hi; simp [E,joinCeilings,show k<q from hi]
    have cer : r.coarse.genCost cr (scanFrom s ro Y) (q+1)=r.coarse.genCost E (scanFrom s ro Y) (q+1):=by
      apply genCost_congr; intro k low _; simp [E,joinCeilings,show ¬k<q by omega,show q<k by omega]
    rw [lco,cel] at bl
    rw [rco,cer] at br
    have el : min (E.left q) x=lo:=by simp [E,joinCeilings,lo,Int.min_assoc]
    have er : min (E.right q) x=ro:=by simp [E,joinCeilings,ro,Int.min_assoc]
    have original : tops ((node l s d r).parts (L++x::R))=X++x::Y:=by
      rw [parts_node _ _ _ _ _ _ _ nl nr];simp [X,Y,tops,top_singleton]
    let F:=node l s d r
    let post:=ls++s::rs
    have plen : post.length=F.fine.size:=by simp [post,F,fine,Tree.size,nls,nrs];omega
    obtain ⟨psz,pflat⟩:=parts_spec (F:=F) plen
    have ub : ∀w∈post,w≤s:=by
      intro w m
      rcases List.mem_append.1 m with ml|mr
      · exact scanBack_upper fl _ ml
      · rcases List.mem_cons.1 mr with rfl|mr
        · exact Int.le_refl _
        · exact scan_upper fr _ mr
    have head:=homogeneous_charge gs s b (F.parts post) (psz ▸ adm) (by rwa [pflat])
    rw [pflat,show F.parts post=l.parts ls++[s]::r.parts rs from parts_node l r s s d ls rs nls nrs] at head
    simp only [tops,List.map_append,List.map_cons,top_singleton,List.count_append,List.count_cons_self] at head
    change contacts gs (marks s b post)≤(tops (l.parts ls)).count s + ((tops (r.parts rs)).count s + 1) at head
    rw [lco,rco] at head
    refine ⟨E,?_⟩
    rw [coarse,original,Tree.genCost_split _ _ _ _ _ _ _ _ _ nX]
    change _ ≤ 1+ (scanBack s (min (E.left q) x) X).count s+
      (scanFrom s (min (E.right q) x) Y).count s+
      l.coarse.genCost E (scanBack s (min (E.left q) x) X) i+
      r.coarse.genCost E (scanFrom s (min (E.right q) x) Y) (q+1)
    rw [el,er]
    have ex : F.retainedContacts C (L++x::R) b gs =
        contacts gs (marks s b post)+l.retainedContacts C ls b gs+r.retainedContacts C rs (p+1) gs := by
      simp [F,retainedContacts,keptRows,fine,←nl,post,ls,rs,lo,ro,p,Nat.add_assoc]
    change F.retainedContacts C _ b gs ≤ _
    rw [ex];omega

theorem contacts_lift_high (gs : List Span) (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat)
    (dim : xs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh xs)
    (adm : Admissible gs b F.widths) :
    ∃D : Ceilings, F.retainedContacts C xs b gs ≤
       3*F.high.genCost D (tops (F.owned (tops (F.parts xs)))) 0+F.ports := by
  obtain ⟨E,small⟩:=contacts_lift_coarse gs F C xs b 0 dim ord fresh adm
  have n : (tops (F.parts xs)).length=F.coarse.size:=by
    simpa [tops,sizes] using congrArg List.length (parts_spec dim).1
  obtain ⟨D,lift⟩:=gen_lift_high F E _ 0 0 n (coarse_ordered F ord) (coarse_fresh F xs dim fresh)
  exact ⟨D,Nat.le_trans small lift⟩

end DequeSplit.Fringe.Cut
