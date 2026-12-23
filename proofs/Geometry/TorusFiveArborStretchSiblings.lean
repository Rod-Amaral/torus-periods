import TorusFiveArborStretchTwo
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

/-- No three different children of one node have the same low output. -/
def Few (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x y o:Fin (p^a),x≠y → x≠o → y≠o → Neighbors p a d z x y → Neighbors p a d z x o → False

theorem quotient (I:x₀<p^(a+1)):x₀/p^a<p:=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos (prime p).pos)).mpr (by rwa [mul_comm,←pow_succ])

theorem siblings {x y o:Fin (3^(a+1))} (ij:x≠y) (il:x≠o) (jl:y≠o)
    (J:x.val≡y.val [MOD 3^a]) (L:x.val≡o.val [MOD 3^a])
    (t:ℕ) (T:x.val≡t [MOD 3^a]):
    x.val≡t [MOD 3^(a+1)] ∨ y.val≡t [MOD 3^(a+1)] ∨ o.val≡t [MOD 3^(a+1)]:=by
  let v:=t%3^(a+1)
  have V:v<3^(a+1):=Nat.mod_lt _ (by positivity)
  have M:x.val≡v [MOD 3^a]:=T.trans ((Nat.mod_modEq _ _).symm.of_dvd
    (pow_dvd_pow _ (Nat.le_succ a)))
  have F {u b:ℕ} (H:u≡b [MOD 3^a]) (E:u/3^a=b/3^a):u=b:=by
    have Q:=Nat.mod_add_div u (3^a)
    rw [show u%3^a=b%3^a from H,E,Nat.mod_add_div] at Q
    exact Q.symm
  have P:x.val/3^a≠y.val/3^a:=fun E=>ij (Fin.ext (F J E))
  have Q:x.val/3^a≠o.val/3^a:=fun E=>il (Fin.ext (F L E))
  have R:y.val/3^a≠o.val/3^a:=fun E=>jl (Fin.ext (F (J.symm.trans L) E))
  have X:=quotient x.isLt
  have Y:=quotient y.isLt
  have O:=quotient o.isLt
  have Z:=quotient V
  have D {i j k v:ℕ} (X:i<3) (Y:j<3) (O:k<3) (Z:v<3)
      (P:i≠j) (Q:i≠k) (R:j≠k):i=v ∨ j=v ∨ k=v:=by omega
  have K:x.val/3^a=v/3^a ∨ y.val/3^a=v/3^a ∨ o.val/3^a=v/3^a:=D X Y O Z P Q R
  have U (b:ℕ) (E:b=v):b≡t [MOD 3^(a+1)]:=E.symm ▸ (Nat.mod_modEq _ _)
  exact K.imp (fun E=>U _ (F M E)) (Or.imp (fun E=>U _ (F (J.symm.trans M) E))
    (fun E=>U _ (F (L.symm.trans M) E)))

#print axioms siblings

end Stretch

end Column

end Repair

end Torus.Compression
