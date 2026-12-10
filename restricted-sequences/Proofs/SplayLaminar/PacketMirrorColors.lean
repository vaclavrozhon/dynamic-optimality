import SplayLaminar.PacketMirrorVolume

namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay.StaticPath SplayTraversal.Fringe SplayTraversal.Physical
open SplayTraversal.Physical.Gap Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Reverse the value order as well as the physical ranks, allowing use
of the same monotone-color oracle without increasing the palette. -/
def color (N : Nat) (f : Nat→Nat) (x : Nat) := f N-f (N-x)

theorem color_mono (N : Nat) (f : Nat→Nat) (mono : Monotone f) :
    Monotone (color N f) :=
  fun _ _ ab=>Nat.sub_le_sub_left (mono (Nat.sub_le_sub_left ab N)) (f N)

theorem reverse_palette (N : Nat) (f : Nat→Nat) (mono : Monotone f) (xs : List Nat) :
    (colors (color N f) xs).card=(colors f (xs.map (N-·))).card := by
  let C:=colors f (xs.map (N-·))
  have image:(colors (color N f) xs)=C.image (f N-·):=by
    ext z
    constructor
    · intro zm
      obtain ⟨y,ym,rfl⟩:=Finset.mem_image.1 zm
      exact Finset.mem_image.2 ⟨f (N-y),Finset.mem_image.2 ⟨N-y,List.mem_toFinset.2
        (List.mem_map_of_mem (List.mem_toFinset.1 ym)),rfl⟩,rfl⟩
    · intro zm
      obtain ⟨v,vm,rfl⟩:=Finset.mem_image.1 zm
      obtain ⟨y,ym,rfl⟩:=Finset.mem_image.1 vm
      obtain ⟨x,xm,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 ym)
      exact Finset.mem_image.2 ⟨x,List.mem_toFinset.2 xm,rfl⟩
  have bound (x : Nat) (xm:x∈C) : x≤f N:=by
    obtain ⟨y,ym,rfl⟩:=Finset.mem_image.1 xm
    obtain ⟨z,_,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 ym)
    exact mono (Nat.sub_le ..)
  rw [image]
  apply Finset.card_image_of_injOn
  intro x xm y ym eq
  have xb:=bound x xm
  have yb:=bound y ym
  change f N-x=f N-y at eq
  omega

theorem row_colors {n N : Nat} {T:BinaryTree Nat} {w:Fin n→Nat} (has:∀i,w i∈T)
    (bound:∀y∈T,y≤N) (i:Fin n) {l h : Nat} (ln:l≤N) (hn:h≤N) (f:Nat→Nat) (mono:Monotone f) :
    (colors (color N f) (rowHits (invT N T) (fun j=>N-w j) i (N-h) (N-l))).card =
      (colors f (rowHits T w i l h)).card :=
  (reverse_palette N f mono _).trans (congrArg (fun xs=>(colors f xs).card) (row_names bound has i ln hn))

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.row_colors
