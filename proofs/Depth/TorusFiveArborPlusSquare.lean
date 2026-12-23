import Mathlib.Data.Nat.Squarefree
import TorusFiveArborPlusTravel
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "P" => ZMod p
variable {S:Finset (XY p)}

variable [NeZero m]

def Room (m p d:ℕ) := ∀q:ℕ,q.Prime → q∣m → q<p ∧ Wide q p d

theorem Multi.spread (h:Multi m n p d f) (hn:0<n) (sq:Squarefree m)
    (wide:Room m p d) (A:Anchor S) {x:M} (B:scene p f x⊆S) (y:M) :
    scene p f y⊆S := by
  let T (a:ℕ) := scene p f (a:M)⊆S
  have H:Stays T m:=by
    intro i j D
    unfold T
    rw [(ZMod.natCast_eq_natCast_iff i j m).mpr D]
    exact id
  suffices U:∀q:ℕ,q.Prime → q∣m → ∃r:ℕ,¬q∣r ∧ Stays T r by
    have := Stays.transitive (NeZero.pos m) H U x.val y.val
    simp only [T,ZMod.natCast_zmod_val] at this
    exact this B
  intro q Q J
  obtain ⟨L,W⟩:=wide q Q J
  let _ : Fact q.Prime:=⟨Q⟩
  let r := m/q
  let s := ordCompl[q] n
  let k := n.factorization q
  have R:r*q=m:=Nat.div_mul_cancel J
  have Y:s*q^k=n:=by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self n q
  have C:r.Coprime q:=Nat.coprime_of_squarefree_mul (R.symm ▸ sq)
  have D: (r*s).Coprime q:=C.mul_left (Nat.coprime_ordCompl Q hn.ne').symm
  have _ : NeZero r:=⟨by intro e;rw [e,zero_mul] at R;exact NeZero.ne m R.symm⟩
  refine ⟨r,fun g=>Q.not_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd g (dvd_refl q)),?_⟩
  unfold T
  rw [←R,←Y] at h
  rw [←R]
  exact h.move (D.mul_right (D.pow_right k)) L W A

end Torus.Near
