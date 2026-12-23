import TorusFiveArborOrbitRayPrimary


namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

theorem Multi.primary_switch [Fact q.Prime] [NeZero r] (h:Multi (r*q^a) (s*q^k) p d f)
    (C:(r*s).Coprime (q^a*q^k)) (ha:0<a) (wide:separation (q^a) p d) (A:OrbitRay.Closed S) :
    Stays (fun x:ℕ=>scene p f (x:ZMod (r*q^a))⊆S) r := by
  intro x y e D
  have E := (ZMod.natCast_eq_natCast_iff x y r).mpr e
  have co:=C.of_dvd (dvd_mul_right r s) (dvd_mul_right (q^a) (q^k))
  rw [←view_eq co x (x:ZMod r) rfl] at D
  rw [←view_eq co y (x:ZMod r) E.symm]
  exact (h.submulti C (x:ZMod r)).primary ha wide A D _
end Torus.Near

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
variable {S:Finset (XY p)}
variable {V U:Finset I}

def Separated (m p d:ℕ):Prop:=129*d+257≤p ∧
  ∀q:ℕ,q.Prime → q∣m → separation (q^m.factorization q) p d

variable [NeZero m]


theorem Multi.primary_propagate (h:Multi m n p d f) (hn:0<n)
    (wide:Separated m p d) (A:OrbitRay.Closed S) {x:M} (B:scene p f x⊆S) (y:M) :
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
  have W:separation (q^a) p d:=wide.2 q Q J
  have R:r*q^a=m:=by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self m q
  have Y:s*q^k=n:=by rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self n q
  have C:r.Coprime q:=(Nat.coprime_ordCompl Q (NeZero.ne m)).symm
  have D: (r*s).Coprime q:=C.mul_left (Nat.coprime_ordCompl Q hn.ne').symm
  have _ : NeZero r:=⟨(Nat.ordCompl_pos q (NeZero.ne m)).ne'⟩
  refine ⟨r,Q.coprime_iff_not_dvd.mp C.symm,?_⟩
  unfold T
  rw [←R,←Y] at h
  rw [←R]
  exact h.primary_switch ((D.pow_right a).mul_right (D.pow_right k)) E W A
end Torus.Near
