import SplayLaminar.SparseLossPublic
import SplayTraversal.MixedLedgerDefs

/-! Sparse monotone descents priced by their actual physical footprint. -/
namespace SplayTraversal.Physical.Record
open SplayTree BinaryTree SplayOrdinary SplayPath SplayTraversal.Sparse SplayTraversal.Public
open Mixed Finset
noncomputable section

private theorem from_list (C:Nat) (price:∀(U:BinaryTree Nat) (xs:List Nat),U.IsBST→
    xs.Nodup→SplayTraversal.Pattern.Avoids xs→(∀x∈xs,x∈U)→VisitCost U xs≤C*(footprint U xs).card)
    (xs:List Nat) {m:Nat} (v:Fin m→Nat) (sz:xs.length=m)
    (entries:∀i:Fin xs.length,xs.get i=v (i.cast sz)) (T:BinaryTree Nat) (b:T.IsBST)
    (has:∀i,v i∈T) (decr:StrictAnti v) :
    (∑i,(path T v i).length)≤C*(names T v).card := by
  subst m
  have same:xs.get=v:=funext entries
  subst v
  have keys:∀x∈xs,x∈T:=by
    intro x xm;obtain ⟨i,rfl⟩:=List.mem_iff_get.1 xm;exact has i
  have sorted:xs.Pairwise (· > ·):=List.pairwise_iff_get.2 (fun i j h=>decr h)
  have avoid:SplayTraversal.Pattern.Avoids xs:=by
    intro a b c sub ca ab
    have ba: b<a:=(List.pairwise_cons.1 (sorted.sublist sub)).1 b (by simp)
    omega
  have nodup:=sorted.imp (fun a=>ne_of_gt a)
  have val:=price T xs b nodup avoid keys
  have vol:∑i:Fin xs.length,(path T xs.get i).length=VisitCost T xs:=by
    have z:=seq_cost xs.get b has
    rw [←rotation_cost_eq_sequence T xs b keys] at z
    rw [visit_eq];exact_mod_cast z.symm
  have keySet : footprint T xs = names T xs.get := original_footprint T xs b keys
  rw [vol,←keySet];exact val

theorem descending_price : ∃ C:Nat,∀{m}(T:BinaryTree Nat)(v:Fin m→Nat),
    T.IsBST→(∀i,v i∈T)→StrictAnti v→(∑i,(path T v i).length)≤C*(names T v).card := by
  obtain ⟨C,bill⟩:=ordinary_partial_avoiding_tight
  refine ⟨C,fun {m} T v b has dec=>from_list C (fun U xs u d a k=>(bill U xs u d a k).2.1)
    (List.ofFn v) v (List.length_ofFn (f:=v)) (fun i=>?_) T b has dec⟩
  simp only [List.get_eq_getElem,List.getElem_ofFn];rfl

end
end SplayTraversal.Physical.Record
#print axioms SplayTraversal.Physical.Record.descending_price
