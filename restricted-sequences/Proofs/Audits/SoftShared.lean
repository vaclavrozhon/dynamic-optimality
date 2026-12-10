import Audits.SoftPattern
import Audits.OscillatorFinite

/-! In a shared group of columns, a rich mark leaves fewer than b larger
columns that can ever occur later in this child. Last occurrences cost
one per column, and the remaining rich marks cost at most b per row. -/
namespace DequeSoft
open DequeMatrix DequeOscMatrix DequeOscFinite
open DequeOscFinite.Field

abbrev SoftField (k b : Nat) :=
  DequeOscFinite.Field (2*k) (fun _=>DequeSoft.Avoids k b)

private theorem forbidden {k b} (F : SoftField k b)
    (H A : Mark F.m F.r F.c) (pre : H.row<A.row)
    (low high : List Nat) (rows : List Nat)
    (lowOrd : low.Pairwise (·<·)) (highOrd : high.Pairwise (·<·))
    (nl : 2*k≤low.length) (nh : b≤high.length)
    (lows : ∀v∈low,v<A.col ∧
      (∃u : Mark F.m F.r F.c, u.col=v ∧ H.row<u.row ∧ u.row<A.row) ∧
      ∃w : Mark F.m F.r F.c, w.col=v ∧ ∀t∈rows,t<w.row)
    (highs : ∀v∈high, A.col<v ∧ v<H.col ∧
      ∃u : Mark F.m F.r F.c, u.col=v ∧ u.row∈rows ∧ A.row<u.row) : False := by
  classical
  let l (i : Fin k) := low[2*i.val]'(by have := i.isLt;omega)
  let r (i : Fin k) := low[2*i.val+1]'(by have := i.isLt;omega)
  let d (i : Fin b) := high[i.val]'(by have := i.isLt;omega)
  have lm (i) : l i∈low := List.getElem_mem _
  have rm (i) : r i∈low := List.getElem_mem _
  have dm (i) : d i∈high := List.getElem_mem _
  let p (i : Fin k) := Classical.choose (lows (l i) (lm i)).2.1
  let q (i : Fin k) := Classical.choose (lows (r i) (rm i)).2.2
  let mid (i : Fin b) := Classical.choose (highs (d i) (dm i)).2.2
  have lp (i : Fin k) := Classical.choose_spec (lows (l i) (lm i)).2.1
  have rq (i : Fin k) := Classical.choose_spec (lows (r i) (rm i)).2.2
  have mg (i : Fin b) := Classical.choose_spec (highs (d i) (dm i)).2.2
  apply F.excludes
  exact {
    guard:=H, center:=A, p:=p,q:=q,mid:=mid, guardRow:=pre
    leftRows:=fun i=>(lp i).2
    middleRows:=fun i=>(mg i).2.2
    rightRows:=fun i j=>(rq i).2 _ (mg j).2.1
    middleCols:=fun i=>by change A.col<(mid i).col ∧ (mid i).col<H.col
                          rw [(mg i).1]
                          exact ⟨(highs _ (dm i)).1,(highs _ (dm i)).2.1⟩
    middleOrder:=fun i j lt=>by change (mid i).col<(mid j).col
                                rw [(mg i).1,(mg j).1]
                                exact highOrd.rel_getElem_of_lt _ _ lt
    arms:=fun i=>by change (p i).col<(q i).col ∧ (q i).col<A.col
                    rw [(lp i).1,(rq i).1]
                    exact ⟨lowOrd.rel_getElem_of_lt _ _ (by omega),(lows _ (rm i)).1⟩
    order:=fun i j lt=>by change (q i).col<(p j).col
                          rw [(rq i).1,(lp j).1]
                          exact lowOrd.rel_getElem_of_lt _ _ (by have : i.val<j.val:=lt;omega) }

theorem shared {k b} (F : SoftField k b) (small : b≤k) : F.Shared := by
  intro rows cols ndR ordC common future
  obtain ⟨H,hrows,hcols⟩ := common
  let old := fun u x=>rows.any (fun t=>decide (t<u) && F.m t x)
  let later := fun u x=>rows.any (fun t=>decide (u<t) && F.m t x)
  have old_iff (u x : Nat) : old u x ↔ ∃t∈rows,t<u ∧ F.m t x := by simp [old,List.any_eq_true]
  have later_iff (u x : Nat) : later u x ↔ ∃t∈rows,u<t ∧ F.m t x := by simp [later,List.any_eq_true]
  let lower := fun u x=>cols.filter (fun a=>old u a && decide (a<x))
  let rich := fun u x=>decide (2*k≤(lower u x).length)
  let major := fun u x=>F.m u x && rich u x
  let minor := fun u x=>F.m u x && !rich u x
  have cover := hit_split rows cols F.m major minor (by intro u _ v _ h; cases a : rich u v <;> simp [a,h,major,minor])
  let last := fun u x=>F.m u x && !later u x
  let active := fun u x=>major u x && later u x
  have split := hit_split rows cols major last active (by
    intro u _ v _ m
    have actual := (Bool.and_eq_true_iff.mp m).1
    cases h : later u v <;> simp [last,active,m,actual,h])
  have lastCost : hits rows cols last≤cols.length := by
    apply singletons _ _ ndR
    intro x _ u hu v hv t z
    have rule (a b : Nat) (hb : b∈rows) (ab : a<b) (oldH : last b x) : ¬last a x := by
      have found := (later_iff a x).2 ⟨b,hb,ab,(Bool.and_eq_true_iff.mp oldH).1⟩
      simp [last,found]
    rcases Nat.lt_trichotomy u v with lt|eq|gt
    · exact False.elim (rule u v hv lt z t)
    · exact eq
    · exact False.elim (rule v u hu gt t z)
  have perRow (u : Nat) (hu : u∈rows) : (cols.filter (active u)).length≤b := by
    let xs := cols.filter (active u)
    have sorted : xs.Pairwise (·<·) := List.Pairwise.filter _ ordC
    apply Nat.le_of_not_gt
    intro long
    cases eq : xs with
    | nil => change b<xs.length at long; rw [eq] at long; simp at long
    | cons a big =>
      have included (v : Nat) (hm : v∈a::big) : v∈cols ∧ F.m u v ∧ rich u v ∧ later u v := by
        rw [←eq] at hm
        obtain ⟨inside,yes⟩ := List.mem_filter.mp (show v∈cols.filter (active u) from hm)
        obtain ⟨ma,la⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨mark,ri⟩ := Bool.and_eq_true_iff.mp ma
        exact ⟨inside,mark,ri,la⟩
      obtain ⟨_ha,ma,ri,_⟩ := included a List.mem_cons_self
      rw [eq] at sorted
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      have nb : b≤big.length := by change b<xs.length at long;rw [eq] at long;simp at long;omega
      let A := F.mark u a ma
      apply forbidden F H A (hrows u hu) (lower u a) big rows (List.Pairwise.filter _ ordC) tail
        (of_decide_eq_true ri) nb
      · intro v m
        obtain ⟨bound,test⟩ := List.mem_filter.mp m
        obtain ⟨pr,less⟩ := Bool.and_eq_true_iff.mp test
        obtain ⟨w,hw,wu,mw⟩ := (old_iff u v).1 pr
        exact ⟨of_decide_eq_true less,⟨F.mark w v mw,rfl,hrows w hw,wu⟩,future v bound⟩
      · intro v m
        obtain ⟨bound,_,_,la⟩ := included v (List.mem_cons_of_mem _ m)
        obtain ⟨w,hw,uw,mw⟩ := (later_iff u v).1 la
        exact ⟨first _ m,hcols _ bound,⟨F.mark w v mw,rfl,hw,uw⟩⟩
  have firstCost : hits rows cols major≤b*rows.length+cols.length := by
    have activeCost : hits rows cols active≤b*rows.length :=
      Nat.le_trans (sum_le rows _ _ perRow) (Nat.le_of_eq (sum_const _ _))
    omega
  let newHit := fun u x=>F.m u x && !old u x
  let repeated := fun u x=>old u x && !rich u x
  have pieces := hit_split rows cols minor newHit repeated (by
    intro u _ x _ m; obtain ⟨t,hm⟩ := Bool.and_eq_true_iff.mp m
    cases o : old u x <;> simp_all [newHit,repeated])
  have initial : hits rows cols newHit≤cols.length := by
    apply singletons _ _ ndR
    intro x _ u hu v hv t z
    have rule (a b : Nat) (ha : a∈rows) (ear : a<b) (oldH : newHit a x) : ¬newHit b x := by
      have oldB := (old_iff b x).2 ⟨a,ha,ear,(Bool.and_eq_true_iff.mp oldH).1⟩
      simp [newHit,oldB]
    rcases Nat.lt_trichotomy u v with lt | eq | gt
    · exact False.elim (rule u v hu lt t z)
    · exact eq
    · exact False.elim (rule v u hv gt z t)
  have limited (u : Nat) (_ : u∈rows) : (cols.filter (repeated u)).length≤2*k := by
    let xs := cols.filter (repeated u)
    apply Nat.le_of_not_gt
    intro long
    have hx : xs[2*k]∈xs := List.getElem_mem long
    have casesX (x : Nat) (mem : x∈xs) : x∈cols ∧ old u x ∧ ¬rich u x := by
      obtain ⟨h,a⟩ := List.mem_filter.mp mem
      have item := Bool.and_eq_true_iff.mp (show (old u x && !(rich u x))=true from a)
      exact ⟨h,item.1,by simpa using item.2⟩
    have low := prefix_count xs cols (List.Pairwise.filter _ ordC) (2*k) long (old u)
      (fun x h=>⟨(casesX x h).1,(casesX x h).2.1⟩)
    exact (casesX _ hx).2.2 (decide_eq_true low)
  have repCost : hits rows cols repeated≤(2*k)*rows.length :=
    Nat.le_trans (sum_le rows _ _ limited) (Nat.le_of_eq (sum_const _ _))
  change hits rows cols F.m≤_
  have size : b*rows.length≤k*rows.length := Nat.mul_le_mul_right _ small
  simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at cover repCost firstCost size ⊢
  omega

end DequeSoft
