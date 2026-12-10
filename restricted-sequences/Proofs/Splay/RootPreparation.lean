import Splay.CompilerNative

/-! Prepare any prescribed ordinary BST with genuine fresh minimum admissions
and single root shifts. The exact preparation length is twice the number of
keys minus the number of vertices on its right spine. -/
namespace DequeSplay
namespace RootPreparation
open Tree

def rightDepth : Tree → Nat
  | .nil => 0
  | .node _ _ r => r |> rightDepth |> Nat.succ

theorem depth_le (t : Tree) : rightDepth t≤t.inorder.length := by
  induction t with
  | nil => exact Nat.le_refl _
  | node x a b _ ih => simp [rightDepth,Tree.inorder];omega

def births : List Op → List Nat
  | [] => []
  | .push x :: w | .pushMax x :: w => x::births w
  | _::w => births w

@[simp] theorem births_append (w q : List Op) : births (w++q)=births w++births q := by
  induction w with
  | nil => rfl
  | cons op w ih => cases op <;> simp_all [births]

def Setup : Op → Prop
  | .push _ | .shift _ => True
  | _ => False

def Preparation (t : Tree) (w : List Op) :=
  NativeRun .nil w t ∧ (∀op∈w,Setup op) ∧ births w=t.inorder.reverse ∧
  w.length+rightDepth t=2*t.inorder.length

theorem exists_run (t : Tree) (ord : t.inorder.Pairwise (·<·)) :
    ∃w,Preparation t w := by
  match t with
  | .nil => exact ⟨[],.nil _,by simp,rfl,rfl⟩
  | .node x .nil r =>
    have sorted : (x::r.inorder).Pairwise (·<·) := by simpa [inorder] using ord
    obtain ⟨lo,ro⟩:=List.pairwise_cons.mp sorted
    obtain ⟨w,run,all,keys,len⟩:=exists_run r ro
    refine ⟨w++[.push x],run.append (NativeStep.push lo).singleton,?_,?_,?_⟩
    · intro op m
      rcases List.mem_append.mp m with old|new
      · exact all op old
      · simp [List.mem_singleton.mp new,Setup]
    · simp [births,keys,inorder]
    · simp [rightDepth,inorder];omega
  | .node x (.node a A B) C =>
    let prev:=Tree.node a A (.node x B C)
    have same : prev.inorder=(Tree.node x (.node a A B) C).inorder := by
      simp [prev,inorder,List.append_assoc]
    obtain ⟨w,run,all,keys,len⟩:=exists_run prev (same.symm ▸ ord)
    refine ⟨w++[.shift x],run.append (NativeStep.shift a x A B C).singleton,?_,?_,?_⟩
    · intro op m
      rcases List.mem_append.mp m with old|new
      · exact all op old
      · simp [List.mem_singleton.mp new,Setup]
    · simp [keys,births,same]
    · rw [same] at len
      simp [prev,rightDepth] at len ⊢
      omega
termination_by 2*t.inorder.length-rightDepth t
decreasing_by
  · have _:=depth_le r
    simp [inorder,rightDepth]
    omega
  · have _:=depth_le C
    simp [inorder,rightDepth]
    omega

end RootPreparation
end DequeSplay
