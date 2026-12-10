import SplayLaminar.GapProjection

/-! A second application of the native capped-far estimate can use the
partition at every retained gap: the full projected far prefix has at
most one operand for each genuine fine color. -/
namespace SplayLaminar.GapProjection
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler

def fineColor (Z : Finset Nat) (x : Nat) : Nat :=
  (Z.filter (fun g=>g≤x)).card

theorem fine_increase {Z : Finset Nat} {a b z : Nat} (az : a<z) (zb : z≤b) (mark : z∈Z) :
    fineColor Z a < fineColor Z b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.2
  constructor
  · intro y ym
    obtain ⟨m,h⟩:=Finset.mem_filter.1 ym
    exact Finset.mem_filter.2 ⟨m,by omega⟩
  · intro eq
    have yes:z∈Z.filter (fun g=>g≤b) := Finset.mem_filter.2 ⟨mark,zb⟩
    rw [←eq] at yes
    have low :=(Finset.mem_filter.1 yes).2
    omega

theorem fine_monotone (Z : Finset Nat) : Monotone (fineColor Z) := by
  intro x y le
  apply Finset.card_le_card
  intro a am
  obtain ⟨h,v⟩:=Finset.mem_filter.1 am
  exact Finset.mem_filter.2 ⟨h,v.trans le⟩

private abbrev Part := Tree×Nat
private def sequence (c : Part) := c.1.inorder++[c.2]

private def parts : Matching → List Part
  | .done _ => []
  | .single x X m => (X,x)::parts m
  | .pair x X y Y m => (X,x)::(Y,y)::parts m

private def restKeys : Matching → List Nat
  | .done t => t.inorder
  | .single _ _ m | .pair _ _ _ _ m => restKeys m

def farNames (m : Matching) : List Nat := (parts m).map Prod.snd

private theorem sequence_parts (m : Matching) :
    (parts m).flatMap sequence ++ restKeys m = m.before.inorder := by
  induction m <;> simp_all [parts,sequence,restKeys,Matching.before,inorder,List.append_assoc]

private def active (Z : Finset Nat) (c : Part) : Bool := (cut Z c.2 c.1).isSome

private theorem active_iff (Z : Finset Nat) (c : Part) :
    active Z c=true ↔ ∃y∈sequence c,y∈Z := by
  constructor
  · intro live
    cases eq:cut Z c.2 c.1 with
    | none => simp [active,eq] at live
    | some p =>
      have mem:p.last∈leaves (cut Z c.2 c.1) := by simp [eq,leaves]
      rw [leaves_cut] at mem
      obtain ⟨here,mark⟩:=List.mem_filter.1 mem
      exact ⟨p.last,here,of_decide_eq_true mark⟩
  · rintro ⟨y,here,mark⟩
    have p:y∈leaves (cut Z c.2 c.1) := by
      rw [leaves_cut]
      exact List.mem_filter.2 ⟨here,decide_eq_true mark⟩
    cases eq:cut Z c.2 c.1 with
    | none => simp [eq,leaves] at p
    | some p => simp [active,eq]

private theorem farCost_card (Z : Finset Nat) (m : Matching) :
    farCost Z m = ((parts m).filter (active Z)).length := by
  induction m with
  | done t => rfl
  | single x X m ih =>
    cases eq:cut Z x X <;> simp [parts,active,farCost,count,eq,ih]
  | pair x X y Y m ih =>
    cases ex:cut Z x X <;> cases ey:cut Z y Y <;>
      simp [parts,active,farCost,count,ex,ey,ih,Nat.add_assoc]

private theorem suffix_bound (c : Part) (h : (sequence c).Pairwise (·<·))
    {z : Nat} (zm : z∈sequence c) : z≤c.2 := by
  change z∈c.1.inorder++[c.2] at zm
  rcases List.mem_append.1 zm with l|r
  · exact Nat.le_of_lt ((List.pairwise_append.1 h).2.2 z l c.2 (List.mem_singleton_self _))
  · exact Nat.le_of_eq (List.mem_singleton.1 r)

private theorem distinct_codes (Z : Finset Nat) (ps : List Part)
    (h : (ps.flatMap sequence).Pairwise (·<·)) :
    (((ps.filter (active Z)).map (fun c=>fineColor Z c.2))).Pairwise (·<·) := by
  induction ps with
  | nil => simp
  | cons c cs ih =>
    change (sequence c ++ cs.flatMap sequence).Pairwise (·<·) at h
    obtain ⟨hc,hs,across⟩:=List.pairwise_append.1 h
    have tail:=ih hs
    by_cases yes:active Z c=true
    · simp only [List.filter_cons,yes,ite_true,List.map_cons,List.pairwise_cons]
      refine ⟨?_,tail⟩
      intro k km
      obtain ⟨v,vm,rfl⟩:=List.mem_map.1 km
      obtain ⟨vp,va⟩:=List.mem_filter.1 vm
      obtain ⟨z,zm,accepted⟩:=(active_iff Z v).1 va
      have zall:z∈cs.flatMap sequence:=List.mem_flatMap.2 ⟨v,vp,zm⟩
      have last:c.2∈sequence c:=List.mem_append_right _ (List.mem_singleton_self _)
      have ord:(sequence v).Pairwise (·<·) := by
        obtain ⟨before,after,eq⟩:=List.append_of_mem vp
        rw [eq,List.flatMap_append,List.flatMap_cons] at hs
        exact (List.pairwise_append.1 (List.pairwise_append.1 hs).2.1).1
      exact fine_increase (across c.2 last z zall) (suffix_bound v ord zm) accepted
    · simpa [List.filter_cons,yes] using tail

theorem far_fine_colors (Z : Finset Nat) (m : Matching) (h : m.before.Ordered) :
    farCost Z m ≤ ((farNames m).map (fineColor Z)).toFinset.card := by
  have all:=sequence_parts m
  unfold Tree.Ordered at h
  rw [←all] at h
  let used := ((parts m).filter (active Z)).map (fun c=>fineColor Z c.2)
  have nd : used.Nodup := (distinct_codes Z _ (List.pairwise_append.1 h).1).imp (fun v=>Nat.ne_of_lt v)
  have sm: used.toFinset ⊆ ((farNames m).map (fineColor Z)).toFinset := by
    intro x xm
    obtain ⟨p,pm,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 xm)
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨p.2,List.mem_map.2 ⟨p,(List.mem_filter.1 pm).1,rfl⟩,rfl⟩)
  have result:= Finset.card_le_card sm
  rw [List.toFinset_card_of_nodup nd] at result
  simpa [used,farCost_card] using result

#print axioms far_fine_colors
end SplayLaminar.GapProjection
