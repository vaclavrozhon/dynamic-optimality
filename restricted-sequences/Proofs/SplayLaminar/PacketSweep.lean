import SplayLaminar.PacketOwnerTags
import SplayLaminar.PacketOwnTape
import SplayLaminar.PacketMoments

/-! A proper monotone-arm interval, with genuine clipped ordinary Splay
matches. The original source path is retained in an own row. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section

inductive SweepRow (hi : Nat) : Nat→Nat→Tree→Tree→Type where
  | idle (lo : Nat) (t : Tree) : SweepRow hi lo lo t t
  | far (lo : Nat) (m : Matching) : SweepRow hi lo lo m.before m.after
  | own (lo x : Nat) (T : BinaryTree Nat) (m : NearMatch) (bst : T.IsBST) (has : x∈T)
      (lower : lo≤x) (upper : x≤hi) (source : m.sourceName=x) (shape : m.before=clip x hi T)
      (tape : ownTape m=frameTape (x+1) hi (descend T x).2) :
      SweepRow hi lo (x+1) (clip lo hi T) m.after

structure Sweep (n hi : Nat) where
  cut : Fin (n+1)→Nat
  state : Fin (n+1)→Tree
  init : (state 0).Ordered
  floor_init : ∀v∈(state 0).inorder,cut 0≤v
  step : ∀i : Fin n,SweepRow hi (cut i.castSucc) (cut i.succ) (state i.castSucc) (state i.succ)

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}
def ownMatch : SweepRow hi l l' t u → Option NearMatch
  | .own _ _ _ m ..=>some m
  | _=>none

def source (r : SweepRow hi l l' t u) := r.ownMatch.map NearMatch.sourceName

def resetsAt (f : Nat→Nat) : SweepRow hi l l' t u → Finset Nat
  | .far _ m=>(Retirement.resetList f none m).toFinset
  | _=>∅

def contactsAt : SweepRow hi l l' t u → Finset Nat
  | .own _ _ _ m ..=>(ownTape m).unzip.1.toFinset
  | _=>∅

theorem floor_mono (r : SweepRow hi l l' t u) : l≤l' := by
  cases r <;> omega

theorem ordered (r : SweepRow hi l l' t u) (ord : t.Ordered) : u.Ordered := by
  cases r with
  | idle => exact ord
  | far m => change m.after.inorder.Pairwise (·<·);rw [m.after_keys];exact ord
  | own x T m bst _ _ _ _ eq _ =>
    have h:=clip_order x hi T bst
    rw [←eq] at h
    change m.before.inorder.Pairwise (·<·) at h
    rw [m.inorder] at h
    exact (List.pairwise_cons.mp h).2

theorem inventory (r : SweepRow hi l l' t u) (bound : ∀v∈t.inorder,l≤v) (y : Nat) :
    y∈u.inorder ↔ y∈t.inorder ∧ l'≤y := by
  cases r with
  | idle => exact ⟨fun h=>⟨h,bound _ h⟩,And.left⟩
  | far m => rw [m.after_keys];exact ⟨fun h=>⟨h,bound _ h⟩,And.left⟩
  | own x T m bst has lx xh src before _ =>
    have mem (a : Nat) : y∈(clip a hi T).inorder ↔ y∈T.toKeyList ∧ a≤y ∧ y≤hi := by
      simp [clip_filter _ bst,inRange]
    have same:=m.inorder
    rw [before,src] at same
    rcases eq_or_ne x y with rfl|ne
    · have uniq:=clip_order x hi T bst
      change (clip x hi T).inorder.Pairwise (·<·) at uniq
      rw [same] at uniq
      constructor
      · intro yes;have impossible:=(List.pairwise_cons.mp uniq).1 _ yes;omega
      · omega
    · have retained:(y∈m.after.inorder ↔ y∈(clip x hi T).inorder):=by rw [same];simp [ne.symm]
      rw [retained,mem,mem]
      constructor
      · rintro ⟨key,low,high⟩
        exact ⟨⟨key,lx.trans low,high⟩,by omega⟩
      · rintro ⟨⟨key,_,high⟩,young⟩
        exact ⟨key,by omega,high⟩

end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

theorem floor_mono : Monotone H.cut :=
  Fin.monotone_iff_le_succ.2 (fun i=>(H.step i).floor_mono)

theorem ordered (t : Fin (n+1)) : (H.state t).Ordered := by
  induction t using Fin.induction with
  | zero=>exact H.init
  | succ i ih=>exact (H.step i).ordered ih

theorem real_floor (t : Fin (n+1)) : ∀y∈(H.state t).inorder,H.cut t≤y := by
  induction t using Fin.induction with
  | zero=>exact H.floor_init
  | succ i ih=>intro y m;exact (((H.step i).inventory ih y).1 m).2

theorem inventory (t : Fin (n+1)) (y : Nat) :
    y∈(H.state t).inorder ↔ y∈(H.state 0).inorder ∧ H.cut t≤y := by
  induction t using Fin.induction with
  | zero=>exact ⟨fun m=>⟨m,H.floor_init _ m⟩,And.left⟩
  | succ i ih=>
    rw [(H.step i).inventory (H.real_floor _) y,ih]
    have h:=(H.step i).floor_mono
    exact ⟨fun s=>⟨s.1.1,s.2⟩,fun s=>⟨⟨s.1,h.trans s.2⟩,s.2⟩⟩

#print axioms inventory
end Sweep
end
end SplayLaminar.Packet
