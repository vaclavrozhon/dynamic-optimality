import Splay.CohortDefectMatching
import Splay.RelaxedMatchGeometry
import Splay.CohortFollow

namespace DequeSplay.Relaxed.SpineMatch
open Forest

theorem retain_sublist (flags : List Bool) (xs : List Nat) : (retain flags xs).Sublist xs := by
  induction flags generalizing xs with
  | nil => exact List.nil_sublist _
  | cons f flags ih =>
    cases xs with
    | nil => cases f <;> exact .slnil
    | cons x xs => cases f with
      | true => exact (ih xs).cons_cons _
      | false => exact (ih xs).cons _

theorem retain_size (flags : List Bool) (xs : List Nat) (sz : flags.length=xs.length) :
    (retain flags xs).length=flags.count true := by
  induction flags generalizing xs with
  | nil => cases xs <;> simp_all [retain]
  | cons f flags ih =>
    cases xs with
    | nil => simp at sz
    | cons x xs => cases f <;> simp_all [retain]

theorem retain_append (bs rs : List Bool) (xs ys : List Nat) (sz : bs.length=xs.length) :
    retain (bs++rs) (xs++ys)=retain bs xs++retain rs ys := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [retain]
  | cons b bs ih =>
    cases xs with
    | nil => simp at sz
    | cons x xs => cases b <;> simp_all [retain]

theorem absent_link {x} (m : SpineMatch) (old : x∈m.before.roots) (gone : x∉m.after.roots) :
    ∃p,(p,x)∈m.links := by
  induction m with
  | done => contradiction
  | single a A m ih =>
    simp only [before,after,roots,List.mem_cons,not_or] at old gone
    exact ih (old.resolve_left gone.1) gone.2
  | pair a A b B m ih =>
    simp only [before,after,roots,List.mem_cons,not_or] at old gone
    rcases old.resolve_left gone.1 with rfl|o
    · exact ⟨a,List.mem_cons_self⟩
    · obtain ⟨p,h⟩:=ih o gone.2
      exact ⟨p,List.mem_cons_of_mem _ h⟩

/-- Complete local description on an arbitrary contiguous interval of the
true path, including both cuts through partially visible physical pairs. -/
theorem selected_window (t : Nat) (K : Forest) (m : SpineMatch) (pre xs post : List Nat)
    (order : (cons t K m.before).Ordered) (path : (cons t K m.before).roots=pre++xs++post) :
    ∃ys p' q',m.after.roots=p'++ys++q' ∧ ys.Sublist xs ∧
    2*ys.length≤xs.length+m.singles+1 ∧
    (∀x∈xs,x∉ys→x=t ∨ ∃p,(p,x)∈m.links) := by
  let flags:=false::m.survivorMask
  let b:=flags.take pre.length
  let rest:=flags.drop pre.length
  let i:=rest.take xs.length
  let e:=rest.drop xs.length
  have sz : flags.length=(pre++xs++post).length := by
    rw [←path]; simp [flags,roots,m.survivorMask_spec.2.1]
  have whole : flags=b++i++e := by
    dsimp [b,i,e,rest]; rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have bp : b.length=pre.length := by simp [b,sz]
  have ix : i.length=xs.length := by simp [i,rest,sz]
  have full : m.after.roots=retain b pre++retain i xs++retain e post := by
    have eq : m.after.roots=retain flags (pre++xs++post) := by
      rw [←path]; exact m.survivorMask_spec.2.2.symm
    rw [eq,whole,retain_append,retain_append]
    · exact bp
    · simp [bp,ix]
  refine ⟨retain i xs,retain b pre,retain e post,full,retain_sublist ..,?_,?_⟩
  · have h:=m.survivorMask_spec.1.window whole
    rw [retain_size _ _ ix,←ix]
    exact h
  · intro x xx nx
    by_cases same : x=t
    · exact .inl same
    right
    have old : x∈m.before.roots := by
      have xin : x∈(cons t K m.before).roots := by rw [path]; simp [xx]
      exact (List.mem_cons.mp xin).resolve_left same
    apply m.absent_link old
    rw [full]
    have ordered: (pre++xs++post).Pairwise (·<·) := path ▸ Cohort.roots_sorted order
    obtain ⟨pord,_,pp⟩:=List.pairwise_append.mp ordered
    have inside : x∈pre++xs := List.mem_append_right _ xx
    have npre : x∉pre := fun h=>Nat.lt_irrefl x ((List.pairwise_append.mp pord).2.2 x h x xx)
    have npost : x∉post := fun h=>Nat.lt_irrefl x (pp x inside x h)
    simp only [List.mem_append,not_or]
    exact ⟨⟨fun h=>npre ((retain_sublist ..).subset h),nx⟩,fun h=>npost ((retain_sublist ..).subset h)⟩

end DequeSplay.Relaxed.SpineMatch
