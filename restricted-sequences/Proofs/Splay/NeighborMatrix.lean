import Splay.NeighborCalendar
import Audits.SoftSquare

/-! Row and column OR of actual previously observed neighbor marks. -/
namespace DequeSplay.Trace
open DequeMatrix DequeOscMatrix DequeSoft

noncomputable def neighborMatrix (H : DequeSplay.Trace) (K : Nat)
    (rowIndex colIndex : Nat→Nat) : Matrix := by
  classical exact fun i j=>decide (∃e : H.NeighborMark, rowIndex e.donor=i ∧
    colIndex e.date=j ∧ (H.farTimes e.target).length≤K)

theorem neighborMatrix_avoids (H : DequeSplay.Trace) (K r c : Nat)
    (rowIndex colIndex : Nat→Nat)
    (rows : ∀{x y}, rowIndex x<rowIndex y→x<y)
    (cols : ∀{x y}, colIndex x<colIndex y→x<y) :
    Avoids (K+2) (K+1) (H.neighborMatrix K rowIndex colIndex) r c := by
  classical
  let M := Mark (H.neighborMatrix K rowIndex colIndex) r c
  have obtainHit (a:M) : ∃e : H.NeighborMark, rowIndex e.donor=a.row ∧
      colIndex e.date=a.col ∧ (H.farTimes e.target).length≤K := by
    simpa [neighborMatrix] using a.hit
  let read (a : M) := Classical.choose (obtainHit a)
  have spec (a : M) : rowIndex (read a).donor=a.row ∧ colIndex (read a).date=a.col ∧
      (H.farTimes (read a).target).length≤K := Classical.choose_spec (obtainHit a)
  intro W
  let Q := W.map read (r':=NeighborMark.donor) (c':=NeighborMark.date)
    (fun a b h=>rows (by simpa [(spec a).1,(spec b).1] using h))
    (fun a b h=>cols (by simpa [(spec a).2.1,(spec b).2.1] using h))
  exact NeighborMark.excludes_oscillator Q.guard Q.center Q.p Q.q Q.mid
    (spec W.center).2.2 Q.leftRows Q.middleRows Q.rightRows Q.middleCols Q.middleOrder Q.arms Q.order

theorem neighborMatrix_budget (H : DequeSplay.Trace) (K r c : Nat)
    (rowIndex colIndex : Nat→Nat)
    (rows : ∀{x y}, rowIndex x<rowIndex y→x<y)
    (cols : ∀{x y}, colIndex x<colIndex y→x<y) :
    mass (H.neighborMatrix K rowIndex colIndex) r c ≤
      DequeSoft.coefficient*((K+2)*max r c) :=
  DequeSoft.soft_rectangle (by omega) (by omega)
    (H.neighborMatrix_avoids K r c rowIndex colIndex rows cols)

end DequeSplay.Trace
