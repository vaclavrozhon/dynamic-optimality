import SplayLaminar.RetainedTop
import SplayLaminar.RetainedSubtreeWindow
import SplayLaminar.RetainedColorInterval

/-! Local retained masks inherit the real execution through the whole input,
including all earlier and intervening queries outside the retained mask. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open Execution
noncomputable section
variable (H:Execution)

theorem rows_agree {T U G : Tree} (top:Top U T) (agree:∀x∈T,x∈G ↔ x∈U)
    {a b:Fin (H.dates+1)} (window:∀i:Fin H.dates,i∈during a b ↔ H.word i∈T) :
    H.keptWindow (keys G) (during a b) = H.rowsOf (keys U) := by
  ext j
  constructor
  · intro jm
    obtain ⟨i,im,rfl⟩:=mem_image.1 jm
    obtain ⟨win,keep⟩:=mem_filter.1 im
    exact mem_filter.2 ⟨mem_range.2 i.isLt,keys_mem.2 ((agree _ ((window i).1 win)).1 (keys_mem.1 (mem_filter.1 keep).2))⟩
  · intro jm
    obtain ⟨valid,src⟩:=mem_filter.1 jm
    let i:Fin H.dates:=⟨j,mem_range.1 valid⟩
    have inside:H.word i∈U:=keys_mem.1 src
    have full:=top.retains inside
    exact mem_image.2 ⟨i,mem_filter.2 ⟨(window i).2 full,mem_filter.2 ⟨valid,keys_mem.2 ((agree _ full).2 inside)⟩⟩,rfl⟩

theorem native_local {T U:Tree} (sub:WholeSubtree T H.input) (top:Top U T) {D:Finset Nat}
    (isolate:keys U⊆D) (forks:forksOf U⊆D) (e:Nat) (ep:1 ≤ e) :
    let W:=H.rowsOf (keys U)
    e*H.contacts D W ≤ colorScale e*(D.card+H.contacts (forksOf U) W+H.historical W+1)+H.rowCost W := by
  obtain ⟨G,gt,marks,agree⟩:=top.lifted sub H.inputBST
  obtain ⟨a,b,_,win⟩:=H.subtree_window sub
  have eq:=rows_agree H top agree win
  have fork:H.forkNames (keys G)=forksOf U:=(native_forks H gt).trans marks
  have work:=H.color_absorb_uniform e ep (keys G) D (native_closed H gt) (fork ▸ forks) a b (by
    intro i time kept
    exact isolate (keys_mem.2 ((agree _ ((win i).1 time)).1 (keys_mem.1 (mem_filter.1 kept).2))))
  dsimp only at work
  rwa [eq,fork] at work

theorem restricted_colors {T:Tree} (sub:WholeSubtree T H.input) {A W:Finset Nat}
    (marks:A⊆keys H.input) (localRows:W⊆H.rowsOf (keys T)) :
    H.contacts A W=H.contacts (A∩keys T) W := by
  unfold Execution.contacts
  apply sum_congr rfl
  intro j jm
  obtain ⟨valid,src⟩:=mem_filter.1 (localRows jm)
  let i : Fin H.dates:= ⟨j,mem_range.1 valid⟩
  apply interval_palette_card
  · intro x xm z zm y ym xy yz
    exact keys_mem.2 (whole_convex H.inputBST sub (keys_mem.1 xm) (keys_mem.1 zm) (keys_mem.1 (marks ym)) xy yz)
  · intro y hit
    exact keys_mem.2 (H.subtree_fresh sub (i:=i) (keys_mem.1 src) hit)

theorem palette_mono {A B X:Finset Nat} (sub:A⊆B) :
    (X.image (color A)).card ≤ (X.image (color B)).card := by
  classical
  let rep (j:Nat) := if h:∃x∈X,color B x=j then (Classical.choose h) else 0
  have contract : X.image (color A)⊆(X.image (color B)).image (fun j=>color A (rep j)) := by
    intro j jm
    obtain ⟨x,xm,rfl⟩:=mem_image.1 jm
    refine mem_image.2 ⟨color B x,mem_image.2 ⟨x,xm,rfl⟩,?_⟩
    have has:∃y∈X,color B y=color B x:=⟨x,xm,rfl⟩
    exact color_refines sub (by simpa [rep,has] using (Classical.choose_spec has).2)
  exact (card_le_card contract).trans card_image_le

theorem contacts_mono {A B:Finset Nat} (sub:A⊆B) (W:Finset Nat) :
    H.contacts A W ≤ H.contacts B W := sum_le_sum (fun _ _ => palette_mono sub)

theorem forks_names (U:Tree) : forksOf U⊆keys U := by
  intro k km
  have p:=SplayTraversal.Public.forks_sublist U
  apply keys_mem.2
  exact mem_iff_mem_toKeyList.2 ((SplayPath.preorder_perm U).mem_iff.1 (p.subset (List.mem_toFinset.1 km)))

theorem upper_cut {T C:Tree} (sub:WholeSubtree T H.input) (top:Top C T) (A:Finset Nat)
    (e:Nat) (ep:1 ≤ e) :
    let W:=H.rowsOf (keys C)
    e*H.contacts A W ≤ colorScale e*((keys C).card+A.card+H.contacts (forksOf C) W+H.historical W+1)+H.rowCost W := by
  let D:=keys C∪A
  have iso:keys C⊆D:=subset_union_left
  have work:=native_local H sub top iso ((forks_names C).trans iso) e ep
  exact (Nat.mul_le_mul_left _ (contacts_mono H (show A⊆D from subset_union_right) _)).trans (work.trans (by
    dsimp only [D]
    gcongr
    exact Finset.card_union_le (keys C) A))
#print axioms upper_cut
#print axioms restricted_colors
end
end SplayLaminar.Preorder.Retained
