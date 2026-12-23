import TorusFiveArborBranchRayFan
namespace Torus.Pencil.Arbor.Depth.BranchRay
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget

theorem match_share (T:Tint 3 (m+1) t z f)
    (X:x<3^m) (Y:y<3^m)
    (V:matchAt 3 (t+1) 0 r ((put i x:ℤ)-put l y) (z (put i x)-z (put l y))):
    f (put l y)=f (put i x):=by
  apply (T.diff (put_lt l Y) (put_lt i X)).mpr
  exact ((Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:t+1≤0+1+(t+1))) V).dvd_iff).mpr
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem fan_cost {l':ZMod 3} (H:Feasible 3 (m+2) n z)
    (T:Tint 3 (m+2) (t+1) z f) (V:Binary (m+2) f A B) (N:A≠B)
    (Z:PartialPrefix 3 m (t+2) (child (child z i) l) (g ∘ put l) A)
    (X:x<3^m) (C:f (put i (put l x))=A) (I:g (put l x)=A) (R:r≠0)
    (K:l'≠i) (E:B-A=r*(l'-i))
    (W:0<(fan m (t+1) r (child z i) l x).card):
    3*groupSize 3 m (g ∘ put l) A≤groupSize 3 (m+1) (f ∘ put l') A:=by
  obtain ⟨o,O,y,Y,F₁⟩:=fan_witness W
  have E₁:=Halves.mass_cost (Ne.symm O) Y X I Z (by omega) F₁ (Lip.sub H.lip i)
  have C₁:f (put i (put o y))=A:=(match_share (T.down H.lip i) X Y F₁).trans C
  have V₁:=T.count (i:=i) (put_lt o Y) C₁ K E
  have P:mass 3 (m+1) (t+1) z i (put o y) r l'≤cross (m+1) (t+1) r z i (put o y):=
    single_le_sum (f:=mass 3 (m+1) (t+1) z i (put o y) r)
      (fun _ _=>Nat.zero_le _) (mem_univ l')
  have L:=load_any (d:=t+1) H.free (put_lt i (put_lt o Y)) R
  rw [load_step H.lip] at L
  have :=(V.down l').total N
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
