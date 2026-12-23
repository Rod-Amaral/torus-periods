import TorusFiveArborOffsetSite
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

theorem leading_ne (Y:Exact p h W):remDigit p h W 0≠0:=by
  rw [remDigit,sub_zero,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro V
  have K:=mul_dvd_mul (dvd_refl ((p:ℤ)^h)) V
  rw [Int.mul_ediv_cancel' Y.1,←pow_succ] at K
  exact Y.2 K

omit [Fact p.Prime] in
theorem recenter (U:Clear p k F₀ G E):Clear p k (fun i=>F₀ i-1) G E:=by
  have P {i:ι} {t c:ℤ} (T:On p k (fun i=>F₀ i-1) G i t c):
      On p k F₀ G i t (c-t):=by
    unfold On at *
    convert T using 1
    ring
  exact fun _ X _ Y _ Z ij il jl _ _ A B C=>U _ X _ Y _ Z ij il jl _ _ (P A) (P B) (P C)

theorem shiftRound (P:Clear p k F₀ G E) (D:0<h) (T:Exact p h (W-1))
    (IE:I⊆E) (JE:J⊆E) (KE:K⊆E) (U:I.Nonempty) (V:J.Nonempty) (X:K.Nonempty)
    (L:∀i∈I,F₀ i≡0 [ZMOD (p:ℤ)^(h+1)]) (M:∀i∈J,F₀ i≡1 [ZMOD (p:ℤ)^(h+1)])
    (R:∀i∈K,F₀ i≡W [ZMOD (p:ℤ)^(h+1)]):
    Rounded p k (units p h I.card) J.card K.card:=by
  let f:=fun i=>F₀ i-1
  have A:Low p f I:=by
    intro i B Q
    have H:(p:ℤ)∣F₀ i:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero h))
      (Int.modEq_zero_iff_dvd.mp (L _ B))
    have Z:(p:ℤ)∣1:=(dvd_sub_right H).mp Q
    exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one Z
  have B (j:ι) (Y:j∈J):(p:ℤ)^h∣f j ∧ remDigit p h (f j) 0=0:=by
    have F: f j≡0 [ZMOD (p:ℤ)^(h+1)]:=by
      simpa only [f,sub_self] using (M _ Y).sub_right 1
    simpa [remDigit] using leading (dvd_zero ((p:ℤ)^h)) F
  have C (l:ι) (Y:l∈K):(p:ℤ)^h∣f l ∧ remDigit p h (f l) 0=remDigit p h (W-1) 0:=
    leading T.1 ((R _ Y).sub_right 1)
  exact Three.round ⟨recenter P,D,leading_ne T,IE,JE,KE,A,fun _ Y=>(B _ Y).1,
    fun _ Y=>(C _ Y).1,fun _ Y=>(B _ Y).2,fun _ Y=>(C _ Y).2⟩ U V X

theorem precision (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (R:∀i∈E,∀j∈E,∀l∈E,Line r s (F i) (F j) (F l))
    (D₀:0<h) (T₀:Exact p h (W-1))
    {col:ι→ℤ} (P:∀i∈E,Site p a h n A B (F i) (col i))
    (IE:I⊆E) (JE:J⊆E) (KE:K⊆E) (U:I.Nonempty) (V:J.Nonempty) (W₁:K.Nonempty)
    (L:∀i∈I,col i=0) (M:∀i∈J,col i=1) (N:∀i∈K,col i=W):
    Rounded p k (units p h I.card) J.card K.card:=by
  have avail (i:ι):∃x y:ℤ,i∈E → Coord p a n A B (F i) x y ∧ x≡col i [ZMOD (p:ℤ)^(h+1)]:=by
    by_cases Z:i∈E
    · obtain ⟨x,y,Q⟩:=P _ Z
      exact ⟨x,y,fun _=>Q⟩
    exact ⟨0,0,fun Y=>False.elim (Z Y)⟩
  choose x y Q using avail
  have J₂:Clear p k x y E:=by
    intro i X j Y l Z ij il jl t c B₁ B₂ B₃
    apply H _ _ _ ij il jl
    exact (Torus.split ((co.pow_right (a+k)).mul_right (co.pow_right n)) _ _ _).mpr
      ⟨R i X j Y l Z,combine (fun _ T=>(Q _ T).1) X Y Z B₁ B₂ B₃⟩
  apply shiftRound J₂ D₀ T₀ IE JE KE U V W₁
  · intro i B
    rw [←L i B]
    exact (Q _ (IE B)).2
  · intro i B
    rw [←M i B]
    exact (Q _ (JE B)).2
  intro i B
  rw [←N i B]
  exact (Q _ (KE B)).2

#print axioms shiftRound
#print axioms precision

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
