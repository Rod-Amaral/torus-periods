import TorusFiveArborEnergyDensity
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}

def tiles (p d k : ℕ) (U : Finset ℕ) := (range (p^(d+k))).filter (fun x => x % p^d ∈ U)

theorem tiles.sub : tiles p d k U ⊆ range (p^(d+k)) := filter_subset _ _

theorem tiles.mem : x ∈ tiles p d k U ↔ x < p^(d+k) ∧ x % p^d ∈ U := by
  simp [tiles]

theorem tiles.point (_P : 0 < p) (L : U ⊆ range (p^d)) (R : r ∈ U) (X : x < p^k) :
    r+p^d*x ∈ tiles p d k U := by
  have B := mem_range.mp (L R)
  rw [tiles.mem,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt B,pow_add]
  refine ⟨?_,R⟩
  have H := Nat.mul_le_mul_left (p^d) X
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at H
  omega

theorem tiles.card (P : 0 < p) (L : U ⊆ range (p^d)) :
    #(tiles p d k U) = U.card * p^k := by
  have Q : 0 < p^d := Nat.pow_pos P
  have W : #(tiles p d k U) = #(U ×ˢ range (p^k)) := by
    apply card_bij' (fun x _ => (x % p^d,x / p^d)) (fun w _ => w.1+p^d*w.2)
    · intro x X
      obtain ⟨V,Z⟩ := tiles.mem.mp X
      rw [mem_product,mem_range,Nat.div_lt_iff_lt_mul Q,mul_comm,←pow_add]
      exact ⟨Z,V⟩
    · intro w W
      obtain ⟨I,J⟩ := mem_product.mp W
      exact tiles.point P L I (mem_range.mp J)
    · intro x _
      exact Nat.mod_add_div x (p^d)
    · rintro ⟨r,x⟩ W
      have R := mem_range.mp (L (mem_product.mp W).1)
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt R,Nat.add_mul_div_left _ _ Q,
        Nat.div_eq_of_lt R,zero_add]
  rw [W,card_product,card_range]

def coherent (p d k g : ℕ) (z : ℕ → ℤ) (U : Finset ℕ) :=
  ∀ x ∈ tiles p d k U, ∀ y ∈ tiles p d k U, ∀ j, d ≤ j →
    (p:ℤ)^j ∣ (y:ℤ)-x → (p:ℤ)^(g+j) ∣ z y-z x

theorem coherent.late [Fact p.Prime] (P : 0 < p) (C : coherent p d k g z U)
    (T : Together p g z (tiles p d k U)) :
    late p d k U.card (fun x : ↥(tiles p d k U) => patch p g z x) univ := by
  intro i I
  let e := Fintype.equivFinOfCardEq (α:=↥U × Fin (p^(i+1)))
    (show Fintype.card _ = U.card*p^(i+1) by simp)
  let a := fun x : ↥(tiles p d k U) => (⟨x.val % p^d,(tiles.mem.mp x.2).2⟩ : ↥U)
  let b := fun x : ↥(tiles p d k U) => (⟨(x.val / p^d) % p^(i+1),
    Nat.mod_lt _ (Nat.pow_pos P)⟩ : Fin (p^(i+1)))
  refine ⟨fun x => e (a x,b x),?_⟩
  intro x _ y _ E
  obtain ⟨R,J⟩ := Prod.mk.inj (e.injective E)
  have A : x.val % p^d = y.val % p^d := congrArg Subtype.val R.symm
  have B : x.val / p^d ≡ y.val / p^d [MOD p^(i+1)] := congrArg Fin.val J.symm
  have W : x.val ≡ y.val [MOD p^(d+i+1)] := by
    rw [add_assoc,pow_add]
    have F := (B.mul_left' (p^d)).add_left (x.val % p^d)
    rw [Nat.mod_add_div,A,Nat.mod_add_div] at F
    exact F
  have X : (p:ℤ)^(d+i+1) ∣ (y.val:ℤ)-x.val := by
    rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    exact W
  refine ⟨X,?_⟩
  have Z := C x x.2 y y.2 _ (by omega) X
  rw [T.low_eq x.2 y.2,pow_add] at Z
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr P.ne'))).mp Z

end Torus.Chain.Canopy.Energy
