import Splay.ExtentPop

namespace DequeSplay.Step
open Forest

/-- Between consecutive states only the individually promoted key can
acquire a smaller left endpoint. Both minimum and maximum admissions
preserve this comparison for all previously present keys. -/
theorem extent_step {t a op b x u} (e : Step t a op b) (o : a.Ordered)
    (old : x∈a.labels) (no : ¬op.Far x) (now : b.Reaches x u) : a.Reaches x u := by
  cases e with
  | push y s future small =>
    rcases now with h|inner
    · have eq : x=y := by simpa [one,roots] using h.1
      have := small x old; omega
    · exact private_one.mp inner
  | pushMax y s future big =>
    rcases now with h|inner
    · have ne : x≠y := Nat.ne_of_lt (big x old)
      exact .inl (h.before_last ne (fun z m=>big z (root_mem m)))
    · rcases private_append.mp inner with earlier|empty
      · exact .inr earlier
      · simp at empty
  | pop => exact pop_reach o now
  | shift pre kids Y p y =>
    let smaller := pre++one p kids
    have afterOrd := (Step.shift (t:=t) pre kids Y p y).ordered o
    have listOrd : (smaller.labels++y::Y.labels).Pairwise (·<·) := by
      simpa only [Ordered,labels_append,one,labels,List.append_nil,smaller] using afterOrd
    have upper : ∀z∈smaller.roots,z<y := fun z m=>
      (List.pairwise_append.mp listOrd).2.2 _ (root_mem m) _ List.mem_cons_self
    have ne : x≠y := fun eq=>no (.inl (eq ▸ rfl))
    rcases now with h|inner
    · have keep := h.before_last ne upper
      apply Or.inl
      simpa only [Top,roots_append,one,roots] using keep
    · apply Or.inr
      simp only [private_append,private_one] at inner ⊢
      rcases inner with (pr|top|kid)|topY|kidY
      · exact .inl pr
      · exact .inr (.inl top.append_left)
      · exact .inr (.inr (.inl kid))
      · exact .inr (.inr (.inr (.inl topY)))
      · exact .inr (.inr (.inr (.inr kidY)))

end DequeSplay.Step

