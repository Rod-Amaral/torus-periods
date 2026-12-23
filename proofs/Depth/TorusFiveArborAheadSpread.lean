import TorusFiveArborAheadSub
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
def Space (m p d:ℕ) := ∀q:ℕ,q.Prime → q∣m → Enough (q^m.factorization q) (m.factorization q) p d

theorem Multi.propagate (h:Multi m n p d f) (hn:0<n)
    (wide:Space m p d) (A:Anchor S) {x:M} (B:scene p f x⊆S) (y:M) :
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

  let _ : Fact q.Prime:=⟨Q⟩
  let r := ordCompl[q] m
  let s := ordCompl[q] n
  let a := m.factorization q
  let k := n.factorization q
  have E:0<a:=Q.factorization_pos_of_dvd (NeZero.ne m) J
  have W:Enough (q^a) a p d:=wide q Q J
  have R:r*q^a=m:=by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self m q
  have Y:s*q^k=n:=by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self n q
  have C:r.Coprime q:=(Nat.coprime_ordCompl Q (NeZero.ne m)).symm
  have D: (r*s).Coprime q:=C.mul_left (Nat.coprime_ordCompl Q hn.ne').symm
  have _ : NeZero r:=⟨(Nat.ordCompl_pos q (NeZero.ne m)).ne'⟩
  refine ⟨r,Q.coprime_iff_not_dvd.mp C.symm,?_⟩
  unfold T
  rw [←R,←Y] at h
  rw [←R]
  exact h.switch ((D.pow_right a).mul_right (D.pow_right k)) E W A
end Torus.Near
