import Splay.SpineExtent

/-! Changes of the physical subtree-minimum relation under an actual pop.
All old threshold incidences are monotone, and a loss removes the winner's
threshold from its larger mate. -/
namespace DequeSplay.Forest

@[simp] theorem private_nil {x u} : ¬nil.Private x u := by simp [Private]

@[simp] theorem private_cons {a C r x u} :
    (cons a C r).Private x u ↔ C.Top x u ∨ C.Private x u ∨ r.Private x u := by
  constructor
  · rintro ⟨p,K,own,top⟩
    rcases has_cons.mp own with ⟨rfl,rfl⟩|h|h
    · exact .inl top
    · exact .inr (.inl ⟨p,K,h,top⟩)
    · exact .inr (.inr ⟨p,K,h,top⟩)
  · rintro (top|⟨p,K,own,top⟩|⟨p,K,own,top⟩)
    · exact ⟨a,C,by simp,top⟩
    · exact ⟨p,K,by simp [own],top⟩
    · exact ⟨p,K,by simp [own],top⟩

@[simp] theorem private_one {a C x u} :
    (one a C).Private x u ↔ C.Top x u ∨ C.Private x u := by simp [one]

@[simp] theorem private_append {s r : Forest} {x u} :
    (s++r).Private x u ↔ s.Private x u ∨ r.Private x u := by
  induction s <;> simp_all [or_assoc]

@[simp] theorem top_nil {x u} : ¬nil.Top x u := by simp [Top,roots]

theorem Top.append_left {s r : Forest} {x u} (h : s.Top x u) : (s++r).Top x u := by
  obtain ⟨xr,y,yr,le⟩ := h
  exact ⟨by simp [xr],y,by simp [yr],le⟩

theorem Top.extend {s r : Forest} {x u} (sub : s.roots⊆r.roots) (h : s.Top x u) : r.Top x u := by
  obtain ⟨xr,y,yr,le⟩ := h
  exact ⟨sub xr,y,sub yr,le⟩

theorem Top.before_last {s : Forest} {y x u} {Y : Forest} (top : (s++one y Y).Top x u)
    (ne : x≠y) (upper : ∀k∈s.roots,k<y) : s.Top x u := by
  obtain ⟨xr,v,vr,le⟩ := top
  simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at xr vr
  have xold := xr.resolve_right ne
  rcases vr with old|rfl
  · exact ⟨xold,v,old,le⟩
  · exact Top.self xold (Nat.le_trans (Nat.le_of_lt (upper x xold)) le)

theorem paired_reach {s : Forest} {x u} (o : s.Ordered) (h : s.pairOff.Private x u) :
    s.Private x u ∨ s.Top x u := by
  induction s using pairOff.induct with
  | case1 => simp [pairOff] at h
  | case2 => exact .inl (by simpa only [pairOff,one] using h)
  | case3 a A b B r ih =>
    have ordA := List.pairwise_cons.mp o
    have tail := List.pairwise_append.mp ordA.2
    have ordB := List.pairwise_cons.mp tail.2.1
    have ordR := (List.pairwise_append.mp ordB.2).2.1
    simp only [pairOff,private_cons,private_append,private_one] at h
    rcases h with ab|(ha|hb)|hr
    · by_cases eq : x=b
      · subst x; obtain ⟨_,w,wr,wu⟩ := ab
        have lo : a<w := by
          simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at wr
          rcases wr with old|rfl
          · exact ordA.1 _ (List.mem_append_left _ (root_mem old))
          · exact ordA.1 _ (List.mem_append_right _ (List.mem_cons_self ..))
        exact .inr ⟨by simp [roots],a,by simp [roots],by omega⟩
      · have back := ab.before_last eq (fun z mz=>tail.2.2 z (root_mem mz) b (by simp [labels]))
        exact .inl (by simp [back])
    · exact .inl (by simp [ha])
    · rcases hb with top|inside
      · exact .inl (by simp [top])
      · exact .inl (by simp [inside])
    · rcases ih ordR hr with hr|hr
      · exact .inl (by simp [hr])
      · exact .inr (hr.extend (fun _ m=>by simp [roots,m]))

theorem pop_reach {p : Nat} {K r : Forest} {x u} (o : (cons p K r).Ordered)
    (h : (K++r.pairOff).Reaches x u) : (cons p K r).Reaches x u := by
  obtain ⟨lower,rest⟩ := List.pairwise_cons.mp o
  obtain ⟨_,ord,apart⟩ := List.pairwise_append.mp rest
  rcases h with ⟨xr,y,yr,yu⟩|inside
  · simp only [roots_append,List.mem_append] at xr yr
    rcases xr with xk|rs
    · apply Or.inr; apply private_cons.mpr; apply Or.inl
      rcases yr with yk|rr
      · exact ⟨xk,y,yk,yu⟩
      · have := apart _ (root_mem xk) _ (root_mem (r.pairOff_roots _ rr))
        exact Top.self xk (by omega)
    · have w := r.pairOff_roots x rs
      have pre : p<y := by
        rcases yr with yl|yr
        · exact lower _ (List.mem_append_left _ (root_mem yl))
        · exact lower _ (List.mem_append_right _ (root_mem (r.pairOff_roots _ yr)))
      exact .inl ⟨by simp [roots,w],p,by simp [roots],by omega⟩
  · rcases private_append.mp inside with fromK|fromR
    · exact .inr (by simp [fromK])
    · rcases paired_reach ord fromR with rPriv|rTop
      · exact .inr (by simp [rPriv])
      · exact .inl (rTop.extend (fun _ m=>by simp [roots,m]))

end DequeSplay.Forest

