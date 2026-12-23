import TorusFiveArborMirror
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

theorem twinActive {n u v:ℕ} (U:u=a+1) (V:v=a+2) (ha:0<a) (odd:2<p)
    (H:Feasible p (a+3) n z) (act:Active (root p z)) (fit:n=heightIndex p u+4)
    (price:heightIndex p u+2≤heightIndex p v):
    ∃i l:ZMod p,l≠i ∧ ∃v:ℤ,∀s:ZMod p,s=i ∨ s=l → ∀x<p^(a+2),z (put s x)≡v [ZMOD (p:ℤ)^3]:=by
  subst u v n
  obtain ⟨i,l,N,F⟩:=H.duplicate odd
  exact ⟨i,l,N,twinsThree ha H price (no_second H.lip H.free act i)
    (no_second H.lip H.free act l) N F⟩

#print axioms twinActive

end Torus.Pencil.Arbor

namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:ZMod 3} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem price729 : heightIndex 3 4 + 2 ≤ heightIndex 3 5 := by
  rw [Wing.tenth,twelfth]

theorem fit729 : 14 = heightIndex 3 4 + 4 := by
  rw [Wing.tenth]

/-- If the first output digit changes, 486 inputs have a common three-digit output prefix. -/
theorem twin729 (H:Feasible 3 (3+3) 14 z) (act:Active (root 3 z)):
    ∃i l:ZMod 3,l≠i ∧ ∃v:ℤ,∀s:ZMod 3,s=i ∨ s=l → ∀x<3^(3+2),z (put s x)≡v [ZMOD (3:ℤ)^3]:=by
  exact twinActive (u:=4) (v:=5) rfl rfl (by decide:0<3) (by decide) H act fit729 price729

#print axioms twin729

end Torus.Pencil.Fuse.Arbor
