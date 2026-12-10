import SplayTraversal.FringeCredits

/-! Packing a monotone list into its actual nonempty color runs, in either
orientation of an ordinary search path. -/
namespace SplayTraversal.Fringe
variable {α : Type}

def colored (key : α→Nat) (c : Nat) (xs : List α) := xs.filter (fun x=>decide (key x=c))

@[simp] theorem mem_colored {key : α→Nat} {c : Nat} {xs : List α} {x : α} :
    x∈colored key c xs ↔ x∈xs ∧ key x=c := by simp [colored]

structure Packing (key : α→Nat) (xs : List α) where
  ids : List Nat
  distinct : ids.Nodup
  support : ∀c,c∈ids ↔ ∃x∈xs,key x=c
  start : ids.head?=xs.head?.map key
  content : (ids.map (fun c=>colored key c xs)).flatten=xs

private theorem stable_tail {xs : List α} {a : α} (key : α→Nat)
    (as : List Nat) (dis : key a∉as) :
    as.map (fun c=>colored key c (a::xs))=as.map (fun c=>colored key c xs) := by
  apply List.map_congr_left
  intro z hz
  have nz:key a≠z:=fun e=>dis (e ▸ hz)
  simp [colored,nz]

theorem pack_exists (key : α→Nat) (R : Nat→Nat→Prop)
    (anti : ∀{a b},R a b→R b a→a=b) (xs : List α)
    (sorted : xs.Pairwise (fun a b=>R (key a) (key b))) : Nonempty (Packing key xs) := by
  induction xs with
  | nil=>exact ⟨⟨[],by simp,by simp,rfl,rfl⟩⟩
  | cons a xs ih=>
    obtain ⟨all,tail⟩:=List.pairwise_cons.mp sorted
    obtain ⟨p⟩:=ih tail
    by_cases repeated:key a∈p.ids
    · obtain ⟨b,mb,same⟩:=(p.support _).mp repeated
      cases xs with
      | nil=>simp at mb
      | cons b0 rest=>
        have eq : key a=key b0 := by
          rcases List.mem_cons.mp mb with e|inside
          · exact same.symm.trans (congrArg key e)
          · exact anti (all b0 List.mem_cons_self) (same ▸ (List.pairwise_cons.mp tail).1 b inside)
        cases e : p.ids with
        | nil=>simp [e] at repeated
        | cons z zs=>
          have head:z=key b0:=by simpa [e] using p.start
          have nd:=p.distinct
          rw [e] at nd
          have newTail : key a∉zs := by rw [eq,←head]; exact (List.nodup_cons.mp nd).1
          refine ⟨⟨p.ids,p.distinct,?_,?_,?_⟩⟩
          · intro c; rw [p.support]; constructor
            · rintro ⟨v,m,k⟩; exact ⟨v,List.mem_cons_of_mem _ m,k⟩
            · rintro ⟨v,m,k⟩
              rcases List.mem_cons.mp m with rfl|m
              · exact ⟨b0,List.mem_cons_self,eq.symm.trans k⟩
              · exact ⟨v,m,k⟩
          · simp [e,head,eq]
          · have old:=p.content
            rw [e] at old ⊢
            have root:key a=z:=eq.trans head.symm
            simp only [List.map_cons,List.flatten_cons] at old ⊢
            rw [stable_tail _ _ newTail]
            have add : colored key z (a::b0::rest)=a::colored key z (b0::rest) := by simp [colored,root]
            rw [add,List.cons_append,old]
    · have no:colored key (key a) xs=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v hv
        exact repeated ((p.support _).mpr ⟨v,(mem_colored.mp hv).1,(mem_colored.mp hv).2⟩)
      refine ⟨⟨key a::p.ids,List.nodup_cons.mpr ⟨repeated,p.distinct⟩,?_,rfl,?_⟩⟩
      · intro c
        simp only [List.mem_cons,p.support]
        constructor
        · rintro (e|⟨v,m,k⟩)
          · exact ⟨a,.inl rfl,e.symm⟩
          · exact ⟨v,.inr m,k⟩
        · rintro ⟨v,m,k⟩
          rcases m with rfl|m
          · exact .inl k.symm
          · exact .inr ⟨v,m,k⟩
      · simp only [List.map_cons,List.flatten_cons]
        rw [stable_tail _ _ repeated,p.content]
        have first:colored key (key a) (a::xs)=[a] := by simpa [colored] using congrArg (List.cons a) no
        simp [first]

end SplayTraversal.Fringe
