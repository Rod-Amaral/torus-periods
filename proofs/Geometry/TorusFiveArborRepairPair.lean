import TorusFiveArborRepairPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

/-- Assignments leaving a pair unseparated. -/
def clash (p a d:ℕ) (g:ι→Point) (i j:ι):Event ι p:=
  {x|¬Gap p a (d+1) (add p (a+d) (g i) (x i)) (add p (a+d) (g j) (x j))}

omit [Fact p.Prime] in
theorem close (H:x∈clash p a d g i j) (K:e<a)
    (Q:(p:ℤ)^e∣(g j).1-(g i).1):
    (p:ℤ)^(e+(d+1)+1) ∣ (add p (a+d) (g j) (x j)).2-(add p (a+d) (g i) (x i)).2:=
  Classical.byContradiction fun V=>H ⟨_,K,Q,V⟩

theorem affineClash (p a d:ℕ) [Fact p.Prime] (g:ι→Point) (i j:ι):
    Affine (clash p a d g i j):=by
  intro x X y Y z Z t
  rintro ⟨e,E,Q,N⟩
  apply N
  have B (i:ι):(add p (a+d) (g i) (x i+t*(y i-z i))).2≡
      (add p (a+d) (g i) (x i)).2+
      (t.val:ℤ)*((add p (a+d) (g i) (y i)).2-(add p (a+d) (g i) (z i)).2)
      [ZMOD (p:ℤ)^(a+d+1)]:=by
    have H:((x i+t*(y i-z i)).val:ℤ)≡(x i).val+(t.val:ℤ)*((y i).val-(z i).val:ℤ) [ZMOD p]:=by
      rw [←ZMod.intCast_eq_intCast_iff];simp
    rw [pow_succ]
    have V:(p:ℤ)^(a+d)*((x i+t*(y i-z i)).val:ℤ)≡
        p^(a+d)*((x i).val+(t.val:ℤ)*((y i).val-(z i).val:ℤ)) [ZMOD (p:ℤ)^(a+d)*p]:=H.mul_left'
    dsimp only [add]
    convert V.add_left (g i).2 using 1
    ring
  apply (((B j).sub (B i)).of_dvd
    (pow_dvd_pow _ (show e+(d+1)+1≤a+d+1 by omega))).dvd_iff.mpr
  convert dvd_add (close X E Q)
    (dvd_mul_of_dvd_right (dvd_sub (close Y E Q) (close Z E Q)) (t.val:ℤ)) using 1
  ring

#print axioms affineClash

end Repair

end Torus.Compression
