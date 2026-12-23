import TorusFiveArborWavePartition
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

theorem atom_eq (L:Lip p₀ z) (a b x y:ℕ) :
    (∑w∈Allowed p₀ (b+1),wt (a+1) w.1 w.2 ((y:ℤ)-x) (z y-z x))=
    ∑j∈range (a+1), if Exact p₀ j ((y:ℤ)-x) then p₀^j else 0:=by
  unfold wt
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases H:Exact p₀ j ((y:ℤ)-x)
  · obtain ⟨⟨d,r⟩,W,U⟩:=some_class H (L H.1) b
    rw [sum_eq_single_of_mem (d,r) W]
    · simp [H,U]
    rintro ⟨e,s⟩ S N
    exact ite_eq_right (fun P=>N (unique_class H P.2 U S W))
  simp [H]

theorem total_eq (L:Lip p₀ z) (a b x:ℕ) :
    (∑w∈Allowed p₀ (b+1),load (a+1) w.1 w.2 z x)=(a+1)*(p₀-1)*p₀^a:=by
  unfold load
  rw [sum_comm]
  simp_rw [atom_eq L]
  rw [sum_comm]
  have e:=sum_congr (rfl:range (a+1)=range (a+1))
    (fun j hj=>count_exact (p:=p₀) (mem_range.mp hj) x)
  rw [e,sum_const,card_range,smul_eq_mul,mul_assoc]

end Torus.Pencil.Arbor.Depth.Wave
