import TorusFiveArborOrbitRayLoomFree
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


theorem boost {X Y Z:Point} (A:d<a) (H:Flat 2 (2^a:ℕ) X Y Z)
    (N:¬Y.1≡X.1 [ZMOD (2:ℕ)]) (S:Z.1≡X.1 [ZMOD (2:ℕ)])
    (T:Y.2≡X.2 [ZMOD (2^d:ℕ)]):Z.2≡X.2 [ZMOD (2^(d+1):ℕ)]:=by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,E⟩:=H
  have C:IsCoprime ((2:ℕ):ℤ) x:=by
    rw [(Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd,Nat.cast_ofNat,hx.dvd_iff]
    exact fun h=>N (Int.modEq_iff_dvd.mpr h).symm
  have D:((2^d:ℕ):ℤ)∣((2^a:ℕ):ℤ):=by simp only [Nat.cast_pow];exact pow_dvd_pow _ A.le
  have R:((2^(d+1):ℕ):ℤ)∣((2^a:ℕ):ℤ):=by simp only [Nat.cast_pow];exact pow_dvd_pow _ A
  have T₁:((2^d:ℕ):ℤ)∣y:=(Int.ModEq.of_dvd D hy).dvd_iff.mpr (Int.modEq_iff_dvd.mp T.symm)
  have T₂:((2:ℕ):ℤ)∣z:=hz.dvd_iff.mpr (Int.modEq_iff_dvd.mp S.symm)
  have J:IsCoprime ((2^(d+1):ℕ):ℤ) x:=by rw [Nat.cast_pow];exact C.pow_left
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,←(Int.ModEq.of_dvd R hw).dvd_iff]
  apply J.dvd_of_dvd_mul_left
  rw [E,pow_succ,Nat.cast_mul]
  exact mul_dvd_mul T₁ T₂

variable (W:West q c r a)

def West.point (i:Node q c r):Point:=(i.2.1.val,(W.use (tone i)).val)

theorem West.propagate (W:West q c r a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (E:i.2.1=k.2.1) (A:d<a+2)
    (H:(W.use (tone i)).val≡(W.use (tone j)).val [MOD 2^d]):
    (W.use (tone i)).val≡(W.use (tone k)).val [MOD 2^(d+1)]:=by
  have N:¬(W.point j).1≡(W.point i).1 [ZMOD (2:ℕ)]:=by
    intro G
    change (j.2.1.val:ℤ)≡i.2.1.val [ZMOD (2:ℕ)] at G
    have V:j.2.1.val≡i.2.1.val [MOD 2]:=by exact_mod_cast G
    exact D (Fin.ext (V.eq_of_lt_of_lt j.2.1.isLt i.2.1.isLt).symm)
  have S:(W.point k).1≡(W.point i).1 [ZMOD (2:ℕ)]:=by simp [West.point,E]
  have T:(W.point j).2≡(W.point i).2 [ZMOD (2^d:ℕ)]:=by
    unfold West.point
    dsimp only
    exact_mod_cast H.symm
  have U:=(boost A L N S T).symm
  simp only [West.point] at U
  exact_mod_cast U

end Torus.Duplex.Loom
