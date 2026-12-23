import TorusFiveArborPlusScenes
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}

local notation "P" => ZMod p
variable {S:Finset (XY p)}

variable {T:ℕ→Prop}

theorem Stays.gcd (H:Stays T m) (K:Stays T n) : Stays T (m.gcd n):=by
  intro x y e X
  obtain ⟨z,a,b⟩:=Nat.chineseRemainder' e
  exact K z y b (H x z a.symm X)

theorem Stays.transitive (M:0<m) (H:Stays T m)
    (step:∀q:ℕ,q.Prime → q∣m → ∃r:ℕ,¬q∣r ∧ Stays T r) :
    ∀ x y, T x → T y := by
  let G (k:ℕ):=0<k ∧ k∣m ∧ Stays T k
  have E:∃k,G k:=⟨m,M,dvd_refl _,H⟩
  let k:=Nat.find E
  obtain ⟨K,L,D⟩:G k:= Nat.find_spec E
  have A:k=1:=by
    by_contra v
    obtain ⟨q,Q,B⟩ := Nat.exists_prime_and_dvd v
    obtain ⟨r,R,c⟩ := step q Q (B.trans L)
    have W:=Nat.gcd_dvd_left k r
    have X:=Nat.gcd_pos_of_pos_left r K
    have Y:k≤k.gcd r:=Nat.find_min' E (show G (k.gcd r) from ⟨X,W.trans L,D.gcd c⟩)
    have Z:k.gcd r=k:=le_antisymm (Nat.le_of_dvd K W) Y
    exact R (B.trans (Z ▸ Nat.gcd_dvd_right k r : k∣r))
  rw [A] at D
  intro x y
  exact D x y (by simp [Nat.ModEq,Nat.mod_one])
end Torus.Near
