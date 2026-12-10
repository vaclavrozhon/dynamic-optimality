import SplayTraversal.StrictDateCounting

/-! At the target's own timestamp a direction block may leave the straight
spine, but cannot take a further edge out of the losing leaf. -/
namespace SplayTraversal.Physical.Date.Counting
open Gap.BlockWords

def ShortArm (w : List Bool) : Prop :=
  ∃(a d b : Bool) (k : Nat) (pre post : List Bool),
    [a]++List.replicate k d++[b]=pre++w++post

def deepFee (w : List Bool) := fees (w.reverse.take 2)

theorem deepFee_append (u v : List Bool) : deepFee v≤deepFee (u++v) := by
  unfold deepFee
  rw [List.reverse_append]
  cases e:v.reverse with
  | nil => simp [fees]
  | cons a v =>
    cases v with
    | nil => simp [fees]
    | cons b v => simp [fees]

private theorem tail_const (k : Nat) (d b : Bool) (p w s : List Bool)
    (e : b::List.replicate k d=p++w++s) : ∀x∈w.tail,x=d := by
  cases w with
  | nil => simp
  | cons a w =>
    simp only [List.tail_cons]
    intro x hx
    have inside : x∈List.replicate k d:=by
      cases p with
      | nil =>
        have tail:List.replicate k d=w++s:=(List.cons.inj e).2
        rw [tail];exact List.mem_append_left _ hx
      | cons z p =>
        have tail:List.replicate k d=p++a::(w++s):=by simpa [List.append_assoc] using (List.cons.inj e).2
        rw [tail];exact List.mem_append_right _ (.tail _ (List.mem_append_left _ hx))
    exact (List.mem_replicate.mp inside).2

private theorem tailLine {a w} (sh : ShortArm (a::w)) :
    ∃d,∀x∈w.reverse.tail,x=d := by
  obtain ⟨f,d,b,k,p,s,eq⟩:=sh
  have h : ∃t,List.replicate k d++[b]=t++w++s:=by
    cases p with
    | nil => exact ⟨[],(List.cons.inj eq).2⟩
    | cons z p => exact ⟨p++[a],by simpa [List.append_assoc] using (List.cons.inj eq).2⟩
  obtain ⟨t,e⟩:=h
  refine ⟨d,tail_const k d b s.reverse w.reverse t.reverse ?_⟩
  simpa [List.append_assoc] using congrArg List.reverse e

theorem short_spent {a w n} (sh : ShortArm (a::w)) (p : Pick w n) :
    n≤deepFee (a::w) := by
  obtain ⟨d,h⟩:=tailLine sh
  have rev:=p.rev
  unfold deepFee
  rw [List.reverse_cons]
  cases e:w.reverse with
  | nil => rw [e] at rev;cases rev;simp [fees]
  | cons x w =>
    cases w with
    | nil => rw [e] at rev;cases rev with | skip _ sub => cases sub;simp [fees]
    | cons y w =>
      rw [e] at rev h
      have hy:=h y (.head _)
      subst y
      have no:(!d)∉w:=by
        intro m;have bad:=h _ (.tail _ m);cases d <;> simp_all
      have bound:=rev.boundCount (!d)
      cases x <;> cases d <;> simp_all [fees,List.count_cons,List.count_eq_zero.mpr]

theorem short_fee {w n} (sh : ShortArm w) (p : Pick w n) :
    n≤1+deepFee w := by
  cases w with
  | nil => cases p;simp [deepFee,fees]
  | cons a w =>
    obtain ⟨j,t,c⟩:=p.dropOne
    have r:=short_spent sh t;omega

theorem ShortArm.factor {w u : List Bool} (sh : ShortArm w) (pre post : List Bool)
    (eq : w=pre++u++post) : ShortArm u := by
  obtain ⟨a,d,b,k,x,y,e⟩:=sh
  exact ⟨a,d,b,k,x++pre,post++y,by rw [e,eq];simp [List.append_assoc]⟩

#print axioms short_spent
end SplayTraversal.Physical.Date.Counting
