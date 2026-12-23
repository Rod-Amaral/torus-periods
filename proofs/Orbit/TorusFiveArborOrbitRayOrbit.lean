import TorusFiveArborOrbitRayGroveAll
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


noncomputable def seed (r x:ℕ):=
  ∏l∈r.primeFactors,l^(component r l+(Nat.clog l x-1))

def guard (r:ℕ):=∏l∈r.primeFactors,l^(Nat.clog l (64*r))

theorem seed_pos (r x:ℕ):0<seed r x:=
  prod_pos fun _ H=>Nat.pow_pos (Nat.mem_primeFactors.mp H).1.pos

theorem guard_pos (r:ℕ):0<guard r:=
  prod_pos fun _ H=>Nat.pow_pos (Nat.mem_primeFactors.mp H).1.pos

theorem seed_divides {f:ℕ→ℕ} (H:S⊆r.primeFactors)
    (F:∀l∈S,l^(f l)∣s): (∏l∈S,l^(f l))∣s:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert l S D ih=>
    have L:=(Nat.mem_primeFactors.mp (H (mem_insert_self ..))).1
    have B:S⊆r.primeFactors:=(subset_insert ..).trans H
    have C:l.Coprime (∏i∈S,i^(f i)):=by
      apply prod_induction _ (l.Coprime) (fun _ _ h g=>h.mul_right g) (Nat.coprime_one_right _)
      intro i I
      have P:=(Nat.mem_primeFactors.mp (B I)).1
      exact ((Nat.coprime_primes L P).mpr (by rintro rfl;exact D I)).pow_right _
    rw [prod_insert D]
    exact (C.pow_left _).mul_dvd_of_dvd_of_dvd (F l (mem_insert_self ..))
      (ih B (fun i I=>F i (mem_insert_of_mem I)))

theorem seed_force (P:p.Prime) (R:0<r) (W:129*(d+8*r)+257≤p)
    (Y:x≤p+1-d):
    Compels r p d (seed r x):=by
  intro s N C T
  apply seed_divides (r:=r) (by exact le_refl _)
  intro l L
  obtain ⟨Q,D,_⟩:=Nat.mem_primeFactors.mp L
  have B:=Nat.le_of_dvd R (Nat.ordProj_dvd r l)
  have V:=Nat.div_le_self d (ordCompl[l] r)
  apply needs Q P R (Q.factorization_pos_of_dvd R.ne' D) (Nat.ordProj_dvd r l)
    (by omega) _ s N C T
  exact Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.clog_mono_right l (by omega)) 1) _
end Torus.High
