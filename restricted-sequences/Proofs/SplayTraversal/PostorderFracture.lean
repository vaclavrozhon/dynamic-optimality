import SplayTraversal.PostorderGuard

/-! A physical path segment may contain separators between its selected keys.
Each separator breaks at most one disjoint same-direction double. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed
noncomputable section

private theorem start_pairs (mid post : List Bool) :
    mid.length ≤ 2*pairCount (mid++post)+2*mid.count false+1 := by
  induction mid using List.twoStepInduction with
  | nil => simp
  | singleton x => simp
  | cons_cons x y mid ih =>
    cases x <;> cases y <;> simp [pairCount] at * <;> omega

private theorem through_pairs (pre mid post : List Bool) :
    mid.length ≤ 2*pairCount (pre++mid++post)+2*mid.count false+2 := by
  induction pre using List.twoStepInduction with
  | nil => simpa using (start_pairs mid post).trans (by omega : _+1≤_+2)
  | singleton x =>
    cases mid with
    | nil => simp
    | cons y mid =>
      have h:=start_pairs mid post
      cases x <;> cases y <;> simp [pairCount] at * <;> omega
  | cons_cons x y pre ih =>
    cases x <;> cases y <;> simp [pairCount] at * <;> omega

private theorem both_losses (fs : List (Frame Nat)) (mark : Nat→Bool)
    (right : ∀f∈fs, mark f.key=true → f.dir=.R) :
    pairCount (fs.map (fun f=>mark f.key)) ≤ ((Date.losses fs).filter mark).length := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => rfl
  | cons_cons f g fs ih =>
    have h:=ih (fun j jm=>right j (by simp [jm]))
    have r:=right f List.mem_cons_self
    have s:=right g (List.mem_cons_of_mem _ List.mem_cons_self)
    cases a:mark f.key <;> cases b:mark g.key <;> by_cases e:f.dir=g.dir <;>
      simp_all [pairCount,Date.losses] <;> omega

theorem fractured_block {T : BinaryTree Nat} {x : Nat} (bst : T.IsBST) (has : x∈T)
    (keys : List Nat) (seg : keys <:+: visited T x) (off : x∉keys)
    (mark : Nat→Bool) (low : ∀y,mark y=true → y < x) :
    keys.length ≤ 2*((Date.losses (descend T x).2).filter mark).length+
        2*(keys.map mark).count false+2 := by
  obtain ⟨pre,post,eq⟩:=seg
  rw [visited_native bst has] at eq
  let fs:=(descend T x).2
  let bs:=fs.map (fun f=>mark f.key)
  have h:=both_losses fs mark (fun f fm yes=>lower_is_right x _ fm (low _ yes))
  have reverse:=congrArg List.reverse eq
  change (pre++keys++post).reverse=((fs.map Frame.key).reverse++[x]).reverse at reverse
  simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.append_assoc] at reverse
  cases split:post.reverse with
  | nil =>
    rw [split,List.nil_append] at reverse
    cases km:keys.reverse with
    | nil => have empty : keys=[]:=by simpa using congrArg List.reverse km
             simp [empty]
    | cons k tail =>
      rw [km,List.cons_append] at reverse
      have kx: k=x:=(List.cons.inj reverse).1
      exact (off (List.mem_reverse.1 (by simp [km,kx]))).elim
  | cons f before =>
    rw [split,List.cons_append] at reverse
    have ids:=(List.cons.inj reverse).2
    have p:=through_pairs (before.map mark) (keys.reverse.map mark) (pre.reverse.map mark)
    have bit: (before.map mark)++keys.reverse.map mark++pre.reverse.map mark=bs:=by
      simpa [List.map_map,Function.comp_def,bs,List.append_assoc] using congrArg (List.map mark) ids
    rw [bit] at p
    simpa only [List.length_map,List.length_reverse,List.map_reverse,List.count_reverse] using
      (p.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _) _))

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.fractured_block
