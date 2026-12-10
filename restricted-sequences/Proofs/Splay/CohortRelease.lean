import Splay.CohortAcquisitions

/-! At every physical date through a donor's retirement the still-clean true
children form an exact terminal segment of its current ordered child list.
They are exposed as a single active block, in acquisition order. -/
namespace DequeSplay.Cohort
open Forest

def names (H : Trace) (p t : Nat) := (acquisitions H p t).map Prod.snd

theorem names_step (H : Trace) (p t : Nat) :
    names H p (t+1) = (names H p t).filter (fun x=>!(clears (H.op t) x))++
      (grants p t (H.pairs t)).map Prod.snd := by
  simp only [names,acquisitions,List.map_append,List.filter_map,Function.comp_def]

private theorem after_pairing (t p : Nat) {s K kids : Forest} (o : (cons t kids s).Ordered)
    (pt : t<p) (old : (cons t kids s).Has p K) :
    ∃X,(kids++s.pairOff).Has p X ∧ X.roots=K.roots++(grants p t s.links).map Prod.snd := by
  have restOrd := (List.pairwise_append.mp (List.pairwise_cons.mp o).2).2.1
  cases eq : grants p t s.links with
  | nil =>
    have no : ∀y,(p,y)∉s.links := by
      intro y link
      have m := (grants_mem (i:=t) (v:=t)).mpr ⟨rfl,link⟩
      rw [eq] at m; contradiction
    refine ⟨K,?_,by simp⟩
    rcases has_cons.mp old with ⟨hp,_⟩|m|m
    · omega
    · exact has_append.mpr (.inl m)
    · exact has_append.mpr (.inr (pair_same m no))
  | cons head tail =>
    have len := bounded_grants s restOrd p t
    rw [eq] at len
    have emp : tail=[] := List.length_eq_zero_iff.mp (by simpa using len)
    subst tail
    obtain ⟨v,y⟩ := head
    have gm : (v,y)∈grants p t s.links := by rw [eq]; simp
    obtain ⟨P,Y,hold,_,now⟩ := actual_install (grants_mem.mp gm).2
    have id := has_unique o old (has_cons.mpr (Or.inr (Or.inr hold)))
    subst K
    exact ⟨P++one y Y,has_append.mpr (.inr now),by simp [one,roots]⟩

private theorem keep_neq (xs : List Nat) (y : Nat) (absent : y∉xs) :
    xs.filter (fun x=>!(y==x)) = xs := by
  apply List.filter_eq_self.mpr
  intro x m
  have ne : y≠x := by rintro rfl; exact absent m
  simp [ne]

private theorem keep_cut (kids front ns : List Nat) (y : Nat)
    (eq : kids++[y]=front++ns) (sorted : (kids++[y]).Pairwise (·<·)) :
    ∃pre, kids=pre++ns.filter (fun x=>!(y==x)) := by
  by_cases empty : ns=[]
  · exact ⟨kids,by simp [empty]⟩
  have last := List.dropLast_concat_getLast empty
  have eq' : kids++[y]=(front++ns.dropLast)++[ns.getLast empty] := by
    rw [List.append_assoc,last,eq]
  obtain ⟨left,tail⟩ := List.append_singleton_inj.mp eq'
  rw [← tail] at last
  have no : y∉ns.dropLast := by
    intro m
    have inside : y∈kids := by rw [left]; exact List.mem_append_right _ m
    exact Nat.lt_irrefl _ ((List.pairwise_append.mp sorted).2.2 y inside y (by simp))
  refine ⟨front,?_⟩
  conv => rhs; rw [← last,List.filter_append,keep_neq _ _ no]
  simpa using left

theorem suffix {H : Trace} {p t : Nat} (valid : t≤H.n) (early : t≤p) {K : Forest}
    (own : (H.atTime t).Has p K) : ∃front,K.roots=front++names H p t := by
  induction t generalizing K with
  | zero => exact ⟨K.roots,by simp [names,acquisitions]⟩
  | succ t ih =>
    let ns := names H p t
    have row := H.step t (by omega)
    generalize oldEq : H.atTime t=a at row
    generalize newEq : H.atTime (t+1)=b at row own
    generalize event : H.op t=op at row
    have ord : a.Ordered := by simpa [oldEq] using H.ordered t (by omega)
    have ord' := row.ordered ord
    have base {D : Forest} (hold : a.Has p D) : ∃front,D.roots=front++ns :=
      ih (by omega) (by omega) (oldEq ▸ hold)
    have absent (miss : p∉a.labels) : ns=[] := by
      have empty := ledger_absent (H:=H) (t:=t) (p:=p) (by omega) (by omega) (oldEq ▸ miss)
      simp [ns,names,empty]
    have all_keep (zs : List Nat) : zs.filter (fun _=>true) = zs := List.filter_eq_self.mpr (fun _ _=>rfl)
    rw [names_step,event]
    cases row with
    | push x old future small =>
      simp only [Trace.pairs,event,grants,List.map_nil,List.append_nil,clears,Bool.not_false,all_keep]
      rcases has_one.mp own with ⟨rfl,rfl⟩|keep
      · have none := absent (by intro mem; exact Nat.lt_irrefl _ (small _ mem))
        exact ⟨_,by change _=_++ns; rw [none,List.append_nil]⟩
      · exact base keep
    | pushMax x old future big =>
      simp only [Trace.pairs,event,grants,List.map_nil,List.append_nil,clears]
      have fresh : x∉ns := by
        intro m
        rcases List.mem_map.mp m with ⟨⟨v,y⟩,seen,rfl⟩
        have info := (acquisition_mem H).mp seen
        obtain ⟨_,zr,_,_⟩ := (H.capture_path info.2.1).interior (H.ordered v (by omega))
        have targetAfter := (H.capture_path info.2.1).interior (H.ordered v (by omega)) |>.2.2.1
        have live := H.survives_until (Nat.le_of_lt info.1) (by omega) (root_mem zr) (by omega : t≤y)
        exact Nat.lt_irrefl _ (big _ (oldEq ▸ live))
      rw [keep_neq ns x fresh]
      rcases has_append.mp own with h|h
      · exact base h
      · rcases has_one.mp h with ⟨rfl,rfl⟩|none
        · have none := absent (by intro mem; exact Nat.lt_irrefl _ (big _ mem))
          exact ⟨[],by change []=[]++ns; simp [none]⟩
        · simp at none
    | pop kids rest =>
      simp only [Trace.pairs,event,oldEq,clears,Bool.not_false,all_keep]
      have mp := has_key own
      have back : p∈(cons t kids rest).labels := by
        simp only [labels_append,labels_pairOff] at mp; simp [labels,mp]
      obtain ⟨D,old⟩ := has_of_key back
      obtain ⟨front,arr⟩ := base old
      obtain ⟨D',seen,add⟩ := after_pairing t p ord (by omega) old
      have eq := has_unique ord' own seen
      subst K
      exact ⟨front,by rw [add,arr,List.append_assoc]⟩
    | shift pre kids Y x y =>
      simp only [Trace.pairs,event,grants,List.map_nil,List.append_nil,clears]
      by_cases px : p=x
      · subst x
        have old : (pre++one p (kids++one y Y)).Has p (kids++one y Y) := by simp
        have same := has_unique ord' own (show (pre++one p kids++one y Y).Has p kids by simp)
        subst K
        obtain ⟨front,arr⟩ := base old
        simp only [roots_append,one,roots] at arr
        have sorted := roots_sorted (child_sorted ord old)
        simp only [roots_append,one,roots] at sorted
        exact keep_cut _ _ _ _ arr sorted
      · have older : (pre++one x (kids++one y Y)).Has p K := by
          simp only [has_append,has_one] at own ⊢
          grind
        obtain ⟨front,arr⟩ := base older
        have none : y∉ns := by
          intro mem
          have zIn : y∈K.roots := by rw [arr]; simp [mem]
          apply root_not_below ord' own (root_mem zIn)
          simp [one,roots]
        rw [keep_neq ns y none]
        exact ⟨front,arr⟩

theorem released {H : Trace} {p : Nat} (valid : p<H.n) (pop : H.op p=.pop p) :
    Place (H.atTime (p+1)) (names H p p) := by
  have row := H.step p valid
  rw [pop] at row
  obtain ⟨_,K,rs,orig,after⟩ := row.next_pop
  have own : (H.atTime p).Has p K := by rw [orig]; simp
  obtain ⟨pre,eq⟩ := suffix (by omega) (by omega) own
  exact .active pre rs.pairOff.roots (by simp [after,eq,List.append_assoc])

end DequeSplay.Cohort
