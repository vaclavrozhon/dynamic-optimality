import Geometry.IntervalPhaseFuture
import Geometry.MixedDFSState
import Geometry.SplitCharge

/-! On a waiting shore nonlast block maxima spend suffix credit; on the
already served interval use the ordinary two-skyline potential. Combine
both with the physical (within-block) bank. -/
namespace DequeSplit.IntervalPhases
open DequeBlocks DequeHeights DequeSplit.Mixed
noncomputable section

abbrev Proper (cs : Blocks) := ∀c∈cs,c≠[]
def waiting (cs : Blocks) := bank cs+2*futureCredit (tops cs)
def served (cs : Blocks) := bank cs+2*potential (tops cs)

private theorem below_tops (t:Int) (cs:Blocks) (p:Proper cs) (old:Below t cs.flatten) :
    Below t (tops cs) := by
  intro x m
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp m
  exact old _ (List.mem_flatten.mpr ⟨c,hc,top_mem (p c hc)⟩)

theorem waiting_up (t b:Int) (cs:Blocks) (p:Proper cs) (old:Below t cs.flatten) :
    (up t b cs).flatten.count t+waiting (up t b cs) ≤ waiting cs+2 := by
  have ma:=future_scan t b (tops cs) (below_tops t cs p old)
  have ph:=up_charge t b cs p old
  rw [tops_up t b cs p old] at ph
  simp only [waiting,tops_up t b cs p old]
  dsimp only at ma
  split at ma <;> omega

theorem served_up (t b:Int) (cs:Blocks) (p:Proper cs) (old:Below t cs.flatten) :
    (up t b cs).flatten.count t+served (up t b cs) ≤ served cs+4 := by
  have ma:=scan_pay t b (tops cs) (below_tops t cs p old)
  have ph:=up_charge t b cs p old
  rw [tops_up t b cs p old] at ph
  simp only [served,tops_up t b cs p old]
  split at ma <;> omega

@[simp] theorem served_flip (cs:Blocks) : served (flip cs)=served cs := by
  simp [served]

theorem served_down (t b:Int) (cs:Blocks) (p:Proper cs) (old:Below t cs.flatten) :
    (down t b cs).flatten.count t+served (down t b cs) ≤ served cs+4 := by
  have non:Proper (flip cs) := by
    intro c m
    obtain ⟨d,dm,rfl⟩:=List.mem_map.mp m
    simpa using p d (List.mem_reverse.mp dm)
  have h:=served_up t b (flip cs) non (by simpa [Below] using old)
  simpa [down] using h

theorem served_snoc (cs:Blocks) (x:List Int) :
    served (cs++[x]) ≤ served cs+2*x.length+4 := by
  have v:=potential_join (tops cs) [top x]
  have one:=potential_le [top x]
  have localFee:=potential_le x
  simp only [List.length_singleton,Nat.mul_one] at one
  simp only [served,bank_append,bank_cons,tops,List.map_append,List.map_cons,List.map_nil] at *
  change _ + (_ + 0) + _ ≤ _
  omega

theorem waiting_tail (x:List Int) (cs:Blocks) :
    waiting cs ≤ waiting (x::cs) := by
  have h:=future_drop (top x) (tops cs)
  simp only [waiting,bank_cons,tops,List.map_cons] at *
  omega

theorem waiting_initial (cs:Blocks) : waiting cs ≤ 2*cs.flatten.length+2*cs.length := by
  have a:=bank_le cs
  have b:=future_stock (tops cs)
  simp only [tops,List.length_map] at b
  simp only [waiting,tops]; omega

end
end DequeSplit.IntervalPhases
