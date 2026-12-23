import TorusFiveFlipFlat
import TorusFivePrimeDensity
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)
variable {u:ℕ}
variable {S T:Finset ℕ}

theorem Feasible.strip_cap (h:Feasible 2 (a+2) (2*(a+2)-1) z)
    (sub:S⊆range (2^(a+2))) {u:ℤ} (row:∀ x∈S,(2:ℤ)^(a+1)∣z x-u) :
    S.card ≤ tau (2^(a+1)) (2^(a+2)) := by
  let e := (equivFin S).symm
  let X (i:Fin S.card) := (e i).val
  have inj : Function.Injective X := fun _ _ he => e.injective (Subtype.ext he)
  have size (i:Fin S.card) : X i<2^(a+2) := mem_range.mp (sub (e i).property)
  let W (x:ℕ) := (z x-u)/2^(a+1)
  have rep (i:Fin S.card) : 2^(a+1)*W (X i)=z (X i)-u :=
    Int.mul_ediv_cancel' (row _ (e i).property)
  let g (i:Fin S.card) : Point := (↑(X i),W (X i))
  rw [transpose_tau (by positivity) (by positivity)]
  apply le_tau (by positivity)
  refine ⟨g,?_⟩
  intro i j k ij ik jk
  rintro ⟨r,s,t,v,rx,ry,sx,sy⟩
  have move {y:Fin S.card} {l:ℤ} (hy:W (X y)-W (X i) ≡ l*v [ZMOD (2^(a+1):ℕ)]) :
      (2:ℤ)*z (X y)-2*z (X i) ≡ l*(2^(a+2)*v) [ZMOD (2^(2*(a+2)-1):ℕ)] := by
    have eq : (2:ℤ)*z (X y)-2*z (X i)=2^(a+2)*(W (X y)-W (X i)) := by
      rw [pow_succ' (2:ℤ),mul_assoc,mul_sub ((2:ℤ)^(a+1)),rep,rep]
      ring
    rw [eq,mul_left_comm l,show 2*(a+2)-1=a+2+(a+1) by omega,pow_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    exact hy.mul_left'
  exact h.free _ (size i) _ (size j) _ (size k) (inj.ne ij) (inj.ne ik) (inj.ne jk)
    ⟨r,s,t,2^(a+2)*v,rx,move ry,sx,move sy⟩

theorem Feasible.shear (h:Feasible 2 (a+2) (2*(a+2)-1) z) :
    Feasible 2 (a+2) (2*(a+2)-1) (fun x => z x+(2:ℤ)^a*x) := by
  refine ⟨?_,tilt_free (d:=a) h.free (by omega)⟩
  intro j x y e
  rw [add_sub_add_comm,←mul_sub]
  exact dvd_add (h.lip e) (dvd_mul_of_dvd_right e _)

#print axioms Feasible.strip_cap
end Torus.Pencil
