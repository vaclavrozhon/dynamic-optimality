import SplayLaminar.SparseLossRawSites

/-! The full fine-port census on the actual partial word can be indexed by
the source date itself; the represented name need not be a requested one. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder.Retained Geometric
noncomputable section
attribute [local instance] Classical.propDecidable

def donorPiece (E:PartialExecution) (i:Fin E.dates) :=Geometric.owner E.input (E.word i)
def portColor (E:PartialExecution) (pos:0<E.dates) (i:Fin E.dates) (y:Nat) :=
  color (keys (donorPiece E i).top) (E.project pos y)
def ports (E:PartialExecution) (pos:0<E.dates) :=univ.sigma fun i=>(E.names i).image (portColor E pos i)

theorem ports_card (E:PartialExecution) (pos:0<E.dates) :
    (ports E pos).card=((all E.input).map (projectedFine E pos)).sum := by
  simp only [ports,card_sigma]
  rw [←geometric_dates E (fun i=>((E.names i).image (portColor E pos i)).card)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p pm
  apply sum_congr rfl
  intro i im
  have owns:donorPiece E i=p:=Geometric.owner_eq E.inputBST ⟨pm,keys_mem.1 (mem_filter.1 im).2⟩
  change ((E.names i).image (fun y=>color (keys (donorPiece E i).top) (E.project pos y))).card =
    ((E.names i).image (fun y=>color (keys p.top) (E.project pos y))).card
  rw [owns]

theorem in_ports (E:PartialExecution) (pos:0<E.dates) (s:E.RawLoss) :
    ⟨s.donor,portColor E pos s.donor s.name⟩∈ports E pos :=
  mem_sigma.2 ⟨mem_univ _,mem_image_of_mem _ s.seen_at_donor⟩

theorem port_mono (E:PartialExecution) (pos:0<E.dates) (i:Fin E.dates) : Monotone (portColor E pos i) :=
  (color_mono _).comp (E.project_mono pos)

theorem local_source {E:PartialExecution} {s:E.RawLoss} (locality:s∈E.localSites) :
    E.word s.receipt∈keys (donorPiece E s.donor).top := by
  have same:s.roster=s.destination:=(mem_filter.1 locality).2
  have mem:donorPiece E s.donor∈all E.input:=(Geometric.owner_spec E.inputBST (request_in (E.skeleton.row_mem s.donor.isLt))).1
  exact keys_mem.2 ((owner_iff E.skeleton mem s.receipt).1 same.symm)

#print axioms ports_card
end
end SplayLaminar.Preorder.PartialExecution.Retained
