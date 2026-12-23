import TorusFiveArborOrbitRayRadial
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


def maximum (b t:ℕ):=if t=1 then if b=0 then 4 else 6 else paintSize b t

theorem two_any {r s:ℕ} (X:0<r):2≤tau r s:=by
  apply le_tau X
  refine ⟨fun _=>(0,0),?_⟩
  intro i j k ij ik jk
  omega

theorem singleton_size (b:ℕ):tau 3 (3^(b+1))=if b=0 then 4 else 6:=by
  by_cases L:b=0
  · subst b
    simpa using plane 3 Nat.prime_three (by decide)
  rw [ite_eq_right L]
  have A:tau 1 1=2:=le_antisymm (tau_bound _ _) (two_any (by decide))
  have J:=transfer_all (b:=b) (by decide:0<1) (by decide:0<1) (by decide)
  rw [A,mul_one,mul_one] at J
  have P:3≤3^b:=Nat.le_self_pow L _
  have E:fullLimit b 2=6:=by unfold fullLimit limit;split_ifs <;>omega
  rw [E] at J
  exact le_antisymm (tau_bound _ _) J

theorem unconstrained (b t N:ℕ):Paint 3 (3^(b+1)) t N ↔ N≤maximum b t:=by
  by_cases L:t=1
  · subst t
    rw [maximum,ite_eq_left rfl,←singleton_size b]
    constructor
    · rintro ⟨f,w,Q⟩
      exact le_tau (by decide) ⟨f,fun i j k A B V R=>
        (Q i j k A B V R).1 (Subsingleton.elim _ _)⟩
    intro J
    obtain ⟨e⟩:Nonempty (Fin N ↪ Fin (tau 3 (3^(b+1)))):=
      Function.Embedding.nonempty_of_card_le (by simpa using J)
    obtain ⟨f,H⟩:=tau_spec (by decide:0<3) (by positivity:0<3^(b+1))
    exact ⟨f ∘ e,fun _=>0,fun _ _ _ a v r h=>
      (H _ _ _ (e.injective.ne a) (e.injective.ne v) (e.injective.ne r) h).elim⟩
  rw [maximum,ite_eq_right L]
  by_cases D:t=0
  · subst t
    have J:paintSize b 0=0:=by simp [paintSize,fullLimit,limit]
    rw [J]
    constructor
    · rintro ⟨f,w,_⟩
      by_contra! R
      exact (w ⟨0,R⟩).elim0
    intro R
    obtain rfl:=Nat.eq_zero_of_le_zero R
    exact ⟨fun _=>(0,0),id,fun i=>i.elim0⟩
  exact all_paint b t N (by omega)

theorem product_all {r s:ℕ} (X:0<r) (Y:0<s) (C:Nat.Coprime 3 (r*s)):
    maximum b (tau r s)≤tau (3*r) (3^(b+1)*s):=
  ((unconstrained _ _ _).mpr le_rfl).move (by decide) X Y (C.mul_left (C.pow_left _))

end Torus.Near.Trit
