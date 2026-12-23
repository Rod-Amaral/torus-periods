import TorusFiveArborOrbitRaySecant
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

theorem power_degree {g:K→K} (Q:Deg 1 g) (n:ℕ):Deg n (fun x=>g x^n):=by
  induction n with
  | zero=>simpa using constDeg 0 (1:K)
  | succ n ih=>simp_rw [pow_succ];exact ih.mul Q

theorem mirrored {x y:K} (L:2<n) (M:n<p)
    (Q:∀t:K,t^(n-1)*(1-t)*x=(1-t)^(n-1)*t*y):x=0:=by
  have E:=(power_degree varDeg (n-2)).scale x
  have R:=(power_degree ((constDeg 1 1).sub varDeg) (n-2)).scale y
  have V:=(E.ext R (t:=id) (s:=((univ:Finset (ZMod p)).erase 0).erase 1)
    (fun _ _ _ _ j=>j) (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩),
        card_erase_of_mem (mem_univ _),card_univ,ZMod.card];omega) (by
      intro t H
      obtain ⟨u,T⟩:=mem_erase.mp H
      have W:=Q t
      rw [show n-1=n-2+1 by omega,pow_succ,pow_succ] at W
      apply mul_left_cancel₀ (mul_ne_zero (mem_erase.mp T).1 (sub_ne_zero.mpr u.symm))
      simp only [id_eq]
      linear_combination W))
  simpa only [one_pow,mul_one,sub_self,zero_pow (show n-2≠0 by omega),mul_zero]
    using congrFun V 1

theorem mirror (H:Arc S) (V:∀u∈S,F u=0) (L:n+1<S.card) (M:n<p)
    (P:∀O∈S,∃W X₀ g,Viewpoint S O W X₀ ∧ Slice n W X₀ F 1 g):n≤2:=by
  by_contra! R
  obtain ⟨O,Y⟩:=card_pos.mp (show 0<S.card by omega)
  obtain ⟨W,X₁,g,U,G⟩:=P O Y
  obtain ⟨u,T,J⟩:=U.binary_hit H (by omega:n-1+1<S.card) (G.size 1) G.nz
  have Q:=(mem_erase.mp T).2
  obtain ⟨W',X₁',g',U',G'⟩:=P u Q
  apply J
  apply mirrored (y:=binary (n-1) W' X₁' (g' 1) O) R M
  intro t
  have E:=G'.secant U' (V _ Y) (1-t)
  rw [sub_sub_cancel] at E
  rw [←G.secant U (V _ Q),←E]
  congr 1
  ext <;>simp only [link] <;>ring

end
end Torus.OrbitRay
