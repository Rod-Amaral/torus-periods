import TorusFiveArborPoolActual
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

variable {f₁ f₂:ι→ℕ}

def actual (p a d:ℕ) (z:ℕ→ℤ) (u v:ℕ):Point:=
  place (p^a) (p^d) 1 0 0 (high p a z u v)

theorem Layout.actual_cap (O:Layout p k I f₁ f₂) (P:Feasible p k h z)
    (K:0<k) (H:k≤h) (A:k≤a) (d:ℕ):
    Cap (p^(a+k)) (p^(a+h+d)) (fun i:I=>actual p a d z (f₁ i.val) (f₂ i.val)):=by
  have E k₁ k₂:(high p k (fun i=>(p:ℤ)^(a-k)*z i) k₁ k₂)=high p a z k₁ k₂:=by
    simp only [high,mul_left_comm (p:ℤ) ((p:ℤ)^(a-k)),←mul_assoc,
      ←pow_add,Nat.add_sub_of_le A]
  have V:=O.cap (increase P (a-k)) K (by omega)
  simp only [E,show k+(a-k+h)=a+h by omega] at V
  have B:((p^a*p^k:ℕ):ℤ)∣1*↑(p^(a+h):ℕ):=by
    rw [one_mul,Int.natCast_dvd_natCast,←pow_add]
    exact pow_dvd_pow _ (by omega)
  have C:=(SectionLine.cap (x:=0) (y:=0) (pow_pos (prime p).pos a) (pow_pos (prime p).pos d)
    B).mpr V
  rw [←pow_add,←pow_add,add_comm d] at C
  exact C

omit [Fact p.Prime] in
theorem actual_xy (p a d:ℕ) (z:ℕ→ℤ) (u v:ℕ):
    (actual p a d z u v).1=(u:ℤ)+(p:ℤ)^a*(v+p*z v) ∧
    (actual p a d z u v).2=(p:ℤ)^d*(u+(p:ℤ)^a*(p*z v)):=by
  simp only [actual,place,high,Nat.cast_pow,one_mul,zero_add]
  exact ⟨by ring,trivial⟩

omit [Fact p.Prime] in
theorem actual_span (p a d:ℕ) (z:ℕ→ℤ) (u v:ℕ):
    (actual p a d z u v).1≡u [ZMOD (p:ℤ)^a] ∧
    (actual p a d z u v).2≡(p:ℤ)^d*u [ZMOD (p:ℤ)^(a+d)]:=by
  rw [(actual_xy p a d z u v).1,(actual_xy p a d z u v).2]
  constructor
  · simp
  rw [mul_add,mul_left_comm ((p:ℤ)^d) ((p:ℤ)^a),pow_add]
  rw [←mul_assoc ((p:ℤ)^a)]
  simp

#print axioms Layout.actual_cap
#print axioms actual_span

end Lift

end SectionLine

end Torus.Compression
