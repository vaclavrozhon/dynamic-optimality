import SplaySplit.PerturbedExteriorCompiler
import SplaySplit.Markers

/-! Literal winning markers and extreme-spine survival for perturbed rows.
Extra single frames are full winners. The marked-single surcharge is
kept attached to physical keys for later disjoint-band summation. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe DequeSplay.StaticPath Finset

namespace Packing

def NewlyMarked (p : Packing Nat) (y : Nat) : Prop :=
  ∃ d : Dir, y ∈ (p.groups d).map SplayTraversal.Physical.Group.winner

private theorem inner_wins (f g : Frame Nat) :
    f.key ∈ (markPair f.dir f g).map SplayTraversal.Physical.Group.winner := by
  rcases f with ⟨d,k,u⟩; rcases g with ⟨e,l,v⟩
  cases d <;> cases e <;> simp [markPair,markSingle,SplayTraversal.Physical.Group.winner]

private theorem outer_wins {f g : Frame Nat} (diff : f.dir ≠ g.dir) :
    g.key ∈ (markPair g.dir f g).map SplayTraversal.Physical.Group.winner := by
  rcases f with ⟨d,k,u⟩; rcases g with ⟨e,l,v⟩
  cases d <;> cases e <;> simp_all [markPair,markSingle,SplayTraversal.Physical.Group.winner]

private theorem lose_or_same_group {x lo hi y : Nat} {f g : Frame Nat} {r : Role}
    (dirF : Direction x f) (dirG : Direction x g)
    (seen : (y,r) ∈ taggedPair (select lo hi f.key) (select lo hi g.key))
    (absent : ∀ d : Dir, y ∉ (markPair d f g).map SplayTraversal.Physical.Group.winner) :
    r = .lose ∨ (y = g.key ∧ ¬(lo ≤ f.key ∧ f.key ≤ hi) ∧ ¬between y f.key x) := by
  have nf : y ≠ f.key := by rintro rfl; exact absent _ (inner_wins ..)
  by_cases fsel : lo ≤ f.key ∧ f.key ≤ hi <;> by_cases gsel : lo ≤ g.key ∧ g.key ≤ hi
  · have disj : (y = g.key ∧ r = .lose) ∨ (y = f.key ∧ r = .win) := by
      simpa [taggedPair,select,fsel,gsel] using seen
    exact .inl (disj.resolve_right (fun h => nf h.1)).2
  · simp [taggedPair,select,fsel,gsel,nf] at seen
  · have yg : y = g.key :=
      (show y = g.key ∧ r = .single by simpa [taggedPair,select,fsel,gsel] using seen).1
    have eq : f.dir = g.dir := by
      by_contra diff
      exact absent g.dir (yg ▸ outer_wins diff)
    refine .inr ⟨yg,fsel,?_⟩
    unfold between
    cases d : f.dir with
    | L => have h := dirF.1 d; have z := dirG.1 (eq ▸ d); omega
    | R => have h := dirF.2 d; have z := dirG.2 (eq ▸ d); omega
  · simp [taggedPair,select,fsel,gsel] at seen

theorem unmarked_role {x lo hi y : Nat} {r : Role} (p : Packing Nat)
    (valid : ∀ f ∈ p.frames, Direction x f) (seen : (y,r) ∈ p.tape lo hi)
    (absent : ¬p.NewlyMarked y) :
    r = .lose ∨ ∃ q, ¬(lo ≤ q ∧ q ≤ hi) ∧ ¬between y q x ∧ Adjacent y q (rayKeys p.frames) := by
  induction p with
  | done => simp [tape] at seen
  | zig f p ih =>
    rcases List.mem_append.mp seen with rest | here
    · have next : ¬p.NewlyMarked y := by
        rintro ⟨d,h⟩
        apply absent
        exact ⟨d,by simp only [groups,List.map_append]; exact List.mem_append_right _ h⟩
      rcases ih (fun a h => valid a (by simp [frames,h])) rest next with loss | ⟨q,b,s,mat⟩
      · exact .inl loss
      · exact .inr ⟨q,b,s,by simpa [frames,rayKeys] using adjacent_append mat [f.key]⟩
    · by_cases chosen : lo ≤ f.key ∧ f.key ≤ hi
      · have h : y = f.key ∧ r = .single := by simpa [select,chosen,taggedPair] using here
        exact False.elim (absent ⟨f.dir,by simp [groups,markSingle,SplayTraversal.Physical.Group.winner,h.1]⟩)
      · simp [select,chosen,taggedPair] at here
  | double f g p ih =>
    rcases List.mem_append.mp seen with rest | here
    · have next : ¬p.NewlyMarked y := by
        rintro ⟨d,h⟩
        apply absent
        exact ⟨d,by simp only [groups,List.map_append]; exact List.mem_append_right _ h⟩
      rcases ih (fun a h => valid a (by simp [frames,h])) rest next with loss | ⟨q,b,s,mat⟩
      · exact .inl loss
      · exact .inr ⟨q,b,s,by simpa [frames,rayKeys,List.append_assoc] using adjacent_append mat [g.key,f.key]⟩
    · rcases lose_or_same_group (valid f (by simp [frames])) (valid g (by simp [frames])) here (by
          intro d h
          exact absent ⟨d,by simp only [groups,List.map_append]; exact List.mem_append_left _ h⟩)
          with loss | ⟨yg,notR,same⟩
      · exact .inl loss
      · exact .inr ⟨f.key,notR,same,p.frames.map Frame.key |>.reverse,[],
          .inl (by simp [frames,rayKeys,yg,List.append_assoc])⟩

theorem surface_after {T : BinaryTree Nat} {x lo hi z : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (outside : x < lo ∨ hi < x) (bounds : lo ≤ hi)
    (survives : OnSurface z (clip lo hi (p.finish T x))) : OnSurface z (clip lo hi T) := by
  rcases outside with low | high
  · obtain ⟨m,pre,post,_,_⟩ := p.genuine_tape_left path bst has low bounds
    have inside : OnSurface z m.after := by simpa [post] using survives
    simpa [pre] using matching_surface inside
  · obtain ⟨m,pre,post,_,_⟩ := p.genuine_tape_right path bst has high bounds
    exact pre ▸ matching_surface (post ▸ survives)

theorem unmarked_survivor {T : BinaryTree Nat} {x lo hi y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (out : x < lo ∨ hi < x) (bounds : lo ≤ hi) (hit : y ∈ hitsIn lo hi T x)
    (present : OnSurface y (clip lo hi (p.finish T x))) (absent : ¬p.NewlyMarked y) :
    Extreme y (hitsIn lo hi T x) := by
  have own : lo ≤ y ∧ y ≤ hi := by simpa [inRange] using (List.mem_filter.mp hit).2
  let view (t : DequeSplay.Tree) := if x < lo then reverseTree t else t
  have real : ∃ m : DequeSplay.RightCompiler.Matching,
      m.before = view (clip lo hi T) ∧ m.after = view (clip lo hi (p.finish T x)) ∧
      SplayTraversal.Fringe.tape m = p.tape lo hi ∧ contacts m = hitsIn lo hi T x := by
    rcases out with near | far
    · simpa [view,near] using p.genuine_tape_left path bst has near bounds
    · simpa [view,show ¬x < lo by omega] using p.genuine_tape_right path bst has far bounds
  obtain ⟨m,pre,post,roles,seen⟩ := real
  have mh : y ∈ (SplayTraversal.Fringe.tape m).map Prod.fst := by
    rwa [SplayTraversal.Fringe.tape_keys,seen]
  obtain ⟨⟨k,r⟩,hr,eq⟩ := List.mem_map.mp mh
  change k = y at eq
  subst k
  have dirs : ∀ f ∈ p.frames, Direction x f := path ▸ (search_facts x T bst).dirs
  rcases p.unmarked_role dirs (roles ▸ hr) absent with loser | ⟨q,no,same,pair⟩
  · subst r
    have uniq : m.before.inorder.Nodup := by
      have u : (clip lo hi T).inorder.Nodup := (clip_order lo hi T bst).imp (fun h => Nat.ne_of_lt h)
      rw [pre]
      by_cases left : x < lo <;> simpa [view,left,reverse_inorder] using u
    have surface : OnSurface y m.after := by
      rw [post]
      by_cases left : x < lo <;> simpa [view,left] using present
    exact touched_extreme bst out bounds (seen ▸ surviving_loser m uniq hr surface)
  · have adj : Adjacent y q (rayKeys (descend T x).2) := path ▸ pair
    have ne := frame_not_source bst (native_adj_hits adj).2
    apply mixed_edge_extreme bst out own no same ne
    rw [visited_native bst has]
    exact adjacent_append adj _

end Packing

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def markedAt (s : Fin (n+1)) (lo hi y : Nat) : Prop :=
  ∃ u : Fin n, u.val < s.val ∧ (H.query u < lo ∨ hi < H.query u) ∧
    Nonempty (Covered (H.tree s) y (H.query u))

theorem cut_marked {i : Fin n} {lo hi y : Nat} (marked : H.markedAt i.castSucc lo hi y) :
    SplaySplit.CutMarked (H.tree i.castSucc) lo hi y := by
  obtain ⟨u,ui,out,cert⟩ := marked
  exact ⟨H.query u,out,H.old_cut u i.castSucc ui,cert⟩

theorem carry_mark {i : Fin n} {lo hi y : Nat} (marked : H.markedAt i.castSucc lo hi y)
    (ym : y ∈ H.tree i.succ) (miss : y ∉ visited (H.tree i.castSucc) (H.query i)) :
    H.markedAt i.succ lo hi y := by
  obtain ⟨u,ui,out,⟨c⟩⟩ := marked
  have outside : H.query i ∉ (.node y c.l c.r : BinaryTree Nat) :=
    fun member => miss ((hit_root_iff (H.bst i.castSucc) (H.present i) c.whole).2 member)
  have whole := (H.packing i).frozen (H.path i) (H.bst i.castSucc) (H.present i) c.whole outside
  let after : Covered (H.after i) y (H.query u) :=
    ⟨c.l,c.r,whole,fun v vm bet => c.covers v ((H.after_member i).1 vm) bet⟩
  exact ⟨u,ui.trans (Nat.lt_succ_self _),out,
    SplaySplit.restrict_cover (H.after_bst i) (H.whole_step i) ym after⟩

theorem now_mark {i : Fin n} {lo hi y : Nat} (out : H.query i < lo ∨ hi < H.query i)
    (ym : y ∈ H.tree i.succ) (fresh : (H.packing i).NewlyMarked y) : H.markedAt i.succ lo hi y := by
  obtain ⟨d,h⟩ := fresh
  obtain ⟨cert⟩ := (H.packing i).fresh_cover (H.path i) (H.bst i.castSucc) (H.present i) d h
  exact ⟨i,Nat.lt_succ_self _,out,SplaySplit.restrict_cover (H.after_bst i) (H.whole_step i) ym cert⟩

theorem marked_singles {i : Fin n} {lo hi : Nat} (out : H.query i < lo ∨ hi < H.query i)
    (E : Finset Nat) (seen : ∀ y ∈ E, y ∈ hitsIn lo hi (H.tree i.castSucc) (H.query i))
    (marked : ∀ y ∈ E, H.markedAt i.castSucc lo hi y)
    (single : ∀ y ∈ E, (y,.single) ∈ (H.packing i).tape lo hi) :
    E.card ≤ 3 + (E ∩ (H.packing i).extraKeys.toFinset).card :=
  cut_marked_singles_by_keys (H.bst i.castSucc) (H.present i) (H.packing i) (H.path i) out E seen
    (fun y ym => H.cut_marked (marked y ym)) single

end BranchTrace
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.unmarked_role
#print axioms SplaySplit.Perturbed.Packing.surface_after
#print axioms SplaySplit.Perturbed.Packing.unmarked_survivor
#print axioms SplaySplit.Perturbed.BranchTrace.carry_mark
#print axioms SplaySplit.Perturbed.BranchTrace.now_mark
#print axioms SplaySplit.Perturbed.BranchTrace.marked_singles
