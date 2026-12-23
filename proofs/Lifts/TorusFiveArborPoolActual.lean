import TorusFiveArborPoolLayout
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

open Offset.Pool.Full.Threshold.Example

theorem layout (H:0<h) (R:0<r) (B:h+r=k):
    Layout p k (grid p k h r) Prod.fst Prod.snd:=by
  have P:=big (p:=p) H
  have Q:p^h<p^k:=Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt (by omega)
  refine ⟨?_,fun _ X=>ht X,fun _ _ _ _ N X Y=>N (Prod.ext X Y),clear H B,?_⟩
  · intro i X
    rw [mem_grid] at X
    omega
  intro i X j Y l Z A D F T
  rw [mem_grid] at X Y Z
  have K (s:ℕ) (E:s=0 ∨ s=p^h):¬(1:ℤ)≡s [ZMOD p]:=by
    have V:(s:ℤ)≡0 [ZMOD p]:=by
      rcases E with rfl|rfl
      · simp
      rw [Int.modEq_zero_iff_dvd,Int.natCast_pow]
      exact dvd_pow_self _ H.ne'
    intro M
    exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one
      (Int.modEq_zero_iff_dvd.mp (M.trans V))
  have J:i.1=1 ∨ j.1=1 ∨ l.1=1:=by omega
  obtain ⟨T,U⟩:=T
  rcases J with J|J|J
  · have V:=K j.1 (by omega)
    rw [J,Nat.cast_one] at T
    exact V T
  · have V:=K l.1 (by omega)
    rw [J,Nat.cast_one] at U
    exact V U
  have V:=K j.1 (by omega)
  rw [J,Nat.cast_one] at U
  exact V U.symm

theorem increase (P:Feasible p k h z) (r:ℕ):
    Feasible p k (r+h) (fun i=>(p:ℤ)^r*z i):=by
  constructor
  · intro i x y M
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right (P.lip M) _
  intro i X j Y l Z A B C T
  apply P.free _ X _ Y _ Z A B C
  have Q:=(scale_line (m:=p^k) (n:=p^h) (A:=Tree.pt p z i) (B:=Tree.pt p z j)
    (C:=Tree.pt p z l) (by decide:0<1) (pow_pos (prime p).pos r)).mp
  apply Q
  simpa only [scale,Tree.pt,Nat.cast_one,one_mul,Nat.cast_pow,pow_add,mul_left_comm
    (p:ℤ) ((p:ℤ)^r)] using T

#print axioms layout
#print axioms increase

end Lift

end SectionLine

end Torus.Compression
