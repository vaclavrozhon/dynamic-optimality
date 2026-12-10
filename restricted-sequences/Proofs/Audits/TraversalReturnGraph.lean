import Std

/-! Ordered rank partition and a three-incidence bound for the graph
of consecutive contacts. Each strictly crossed edge has at most one
possible starting vertex among its rightward crossers. -/
namespace DequeTraversal.ReturnGraph
open Classical
noncomputable section

abbrev Edge := Nat×Nat

def crosses (e g : Edge) : Prop := e.1<g.1 ∧ g.1<e.2 ∧ e.2<g.2

private def finalEdge (E : List Edge) (e : Edge) : Prop := ¬∃g∈E,g.1=e.1 ∧ e.2<g.2
private def laterIncoming (E : List Edge) (e : Edge) : Prop :=
  ∃a∈E,a.2=e.2 ∧ a.1<e.1 ∧ ¬finalEdge E a

private def token (E : List Edge) (e : Edge) : Sum Nat (Sum Nat Nat) :=
  if finalEdge E e then .inl e.1 else if laterIncoming E e then .inr (.inr e.2) else .inr (.inl e.2)

private theorem extender {E : List Edge} {e : Edge} (h : ¬finalEdge E e) :
    ∃z∈E,z.1=e.1 ∧ e.2<z.2 := Classical.byContradiction (fun no=>h no)

private theorem nonlast_pair {E : List Edge} (forward : ∀a∈E,a.1<a.2)
    (unique : ∀e∈E,∀p∈E,∀q∈E,crosses e p→crosses e q→p.1=q.1)
    {a b : Edge} (am : a∈E) (bm : b∈E) (ab : a.1<b.1) (dest : a.2=b.2)
    (af : ¬finalEdge E a) (bf : ¬finalEdge E b) (prev : laterIncoming E a) : False := by
  obtain ⟨c,cm,cd,ca,_⟩:=prev
  obtain ⟨u,um,us,ul⟩:=extender af
  obtain ⟨v,vm,vs,vl⟩:=extender bf
  have f1:=forward a am;have f2:=forward b bm
  have eq:=unique c cm u um v vm ⟨by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega⟩
  omega

/-- At most one final outgoing edge per source and two other edges
per destination. The source and destination inventories may overlap. -/
theorem ordered_edge_count (E : List Edge) (S D : List Nat) (nd : E.Nodup)
    (forward : ∀e∈E,e.1<e.2) (src : ∀e∈E,e.1∈S) (dst : ∀e∈E,e.2∈D)
    (crossing : ∀e∈E,∀p∈E,∀q∈E,crosses e p→crosses e q→p.1=q.1) :
    E.length≤S.length+2*D.length := by
  have inj {a b : Edge} (am : a∈E) (bm : b∈E) (same : token E a=token E b) : a=b := by
    by_cases af : finalEdge E a <;> by_cases bf : finalEdge E b
    · have first : a.1=b.1 := by simpa [token,af,bf] using same
      have last : a.2=b.2 := by
        rcases Nat.lt_trichotomy a.2 b.2 with less|eq|more
        · exact False.elim (af ⟨b,bm,first.symm,less⟩)
        · exact eq
        · exact False.elim (bf ⟨a,am,first,more⟩)
      exact Prod.ext first last
    · by_cases h:laterIncoming E b <;> simp [token,af,bf,h] at same
    · by_cases h:laterIncoming E a <;> simp [token,af,bf,h] at same
    · by_cases ac : laterIncoming E a <;> by_cases bc : laterIncoming E b
      · have dest : a.2=b.2:=by simpa [token,af,bf,ac,bc] using same
        rcases Nat.lt_trichotomy a.1 b.1 with ab|eq|ba
        · exact False.elim (nonlast_pair forward crossing am bm ab dest af bf ac)
        · exact Prod.ext eq dest
        · exact False.elim (nonlast_pair forward crossing bm am ba dest.symm bf af bc)
      · simp [token,af,bf,ac,bc] at same
      · simp [token,af,bf,ac,bc] at same
      · have dest : a.2=b.2:=by simpa [token,af,bf,ac,bc] using same
        rcases Nat.lt_trichotomy a.1 b.1 with ab|eq|ba
        · exact False.elim (bc ⟨a,am,dest,ab,af⟩)
        · exact Prod.ext eq dest
        · exact False.elim (ac ⟨b,bm,dest.symm,ba,bf⟩)
  have clean : (E.map (token E)).Nodup:=List.pairwise_map.mpr
    (nd.imp_of_mem (fun ha hb ne same=>ne (inj ha hb same)))
  let target : List (Sum Nat (Sum Nat Nat)):=S.map Sum.inl++
    D.map (fun j=>Sum.inr (Sum.inl j))++D.map (fun j=>Sum.inr (Sum.inr j))
  have cap : E.map (token E)⊆target := by
    intro t ht
    obtain ⟨e,eh,rfl⟩:=List.mem_map.mp ht
    by_cases last : finalEdge E e
    · simp [token,last,target,src e eh]
    · by_cases later : laterIncoming E e <;> simp [token,last,later,target,dst e eh]
  have bound:=clean.length_le_of_subset cap
  simp only [target,List.length_map,List.length_append] at bound;omega

/-- Every designated rank is a singleton; the remaining ranks are grouped
by the consecutive gaps between designated ranks. -/
def rankPart (S : List Nat) (x : Nat) : Nat :=
  2*(S.filter (fun s=>decide (s<x))).length+(if x∈S then 1 else 0)

private theorem prefix_le (S : List Nat) {x y : Nat} (xy:x≤y) :
    (S.filter (fun s=>decide (s<x))).length≤(S.filter (fun s=>decide (s<y))).length :=
  by
    induction S with
    | nil => simp
    | cons z S ih =>
      by_cases xh:z<x <;> by_cases yh:z<y <;> simp [xh,yh] <;> omega

private theorem prefix_strict {S : List Nat} (nd : S.Nodup) {x y : Nat} (sx : x∈S) (xy:x<y) :
    (S.filter (fun s=>decide (s<x))).length<(S.filter (fun s=>decide (s<y))).length := by
  let L:=S.filter (fun s=>decide (s<x))
  let R:=S.filter (fun s=>decide (s<y))
  have nx : x∉L:=by simp [L]
  have unique : (x::L).Nodup:=List.nodup_cons.mpr ⟨nx,nd.filter _⟩
  have cap : x::L⊆R := by
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · subst z;exact List.mem_filter.mpr ⟨sx,decide_eq_true xy⟩
    · obtain ⟨inS,zx⟩:=List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨inS,decide_eq_true (Nat.lt_trans (of_decide_eq_true zx) xy)⟩
  exact unique.length_le_of_subset cap

theorem rankPart_strict {S : List Nat} (nd : S.Nodup) {x y : Nat} (xy:x<y) (picked:x∈S ∨ y∈S) :
    rankPart S x<rankPart S y := by
  by_cases sx:x∈S
  · have gaps:=prefix_strict nd sx xy
    unfold rankPart;split <;> split <;> omega
  · have sy:=picked.resolve_left sx
    have gaps:=prefix_le S (Nat.le_of_lt xy)
    simp only [rankPart,ite_eq_right sx,ite_eq_left sy];omega

theorem rankPart_nondecreasing {S : List Nat} (nd : S.Nodup) {x y : Nat} (xy:x≤y) :
    rankPart S x≤rankPart S y := by
  by_cases same:x=y
  · subst y;omega
  · by_cases pick:x∈S∨y∈S
    · exact Nat.le_of_lt (rankPart_strict nd (by omega) pick)
    · have nx:x∉S:=fun h=>pick (Or.inl h)
      have ny:y∉S:=fun h=>pick (Or.inr h)
      have gaps:=prefix_le S xy
      simp only [rankPart,ite_eq_right nx,ite_eq_right ny];omega

theorem rankPart_range (S : List Nat) (x : Nat) : rankPart S x<2*S.length+2 := by
  have cap:=List.length_filter_le (fun s : Nat=>decide (s<x)) S
  unfold rankPart;split <;> omega

end
end DequeTraversal.ReturnGraph
