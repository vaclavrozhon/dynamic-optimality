import SplayLaminar.MixedSparseProjection
import SplayLaminar.MixedFineDefinition

/-! The rows use the literal input schedule; the rank color uses its
unchanged query tree. Physical targets before coloring may be extra keys. -/
namespace SplayLaminar.Mixed.PartialExecution
open Finset SplayOrdinary SplayLaminar.Preorder.Retained.Geometric
noncomputable section
def projectedFine (E:PartialExecution) (pos:0<E.dates) (p:Piece) :=
  ∑i∈E.skeleton.pieceRows p.top,
    ((E.names i).image (fun y=>Preorder.color (Preorder.Retained.keys p.top) (E.project pos y))).card
end
end SplayLaminar.Mixed.PartialExecution
