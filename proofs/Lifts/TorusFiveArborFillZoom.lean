import TorusFiveArborTiltInterval
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Pass (m:ℕ) (t c:ℤ) (P:Point) := P.1≡t*P.2+c [ZMOD m]

def Hole (m k:ℕ) (f:ι→Point) (V:Finset ι) (P:Point) :=
  ∀t c:ℤ,Pass m t c P → (pick m (fun y=>t*y+c) f V).card<k

theorem missing (hm:0<m) (H:V.card<m*k) (t:ℤ) :
    ∃c:ℤ,(pick m (fun y=>t*y+c) f V).card<k :=by
  let _:NeZero m:=⟨hm.ne'⟩
  by_contra! L
  have K:(∑_c:ZMod m,k)≤∑c:ZMod m,(pick m (fun y=>t*y+c.val) f V).card :=
    sum_le_sum fun c _=>L c.val
  rw [translate_sum f V (fun y=>t*y),sum_const,card_univ,ZMod.card,smul_eq_mul] at K
  exact H.not_ge K

theorem short (hm:0<m) (B:Bound m k f V) (G:(pick m (fun y=>t*y+c) f V).card<k) :
    V.card<m*k := by
  by_contra! Q
  have L:=lower_bound (d:=0) hm (fun y=>t*y+c) (by omega:m*k≤V.card+0)
    (fun z=>by simp only [add_assoc]; exact B _ (c+z))
  omega

variable [Fact p.Prime]

def rise (p:ℕ) (x y:ℤ) (Q:Point):Point := (x+p*Q.1,y+p*Q.2)

theorem descend (A:Pass (p*m) t c (rise p x y Q)):
    ∃b:ℤ, t*y+c=x+p*b ∧ Pass m t b Q:=by
  have J:x+p*Q.1≡t*(y+p*Q.2)+c [ZMOD ↑(p*m:ℕ)]:=A
  have L:=J.of_dvd (show (p:ℤ)∣↑(p*m:ℕ) by rw [Nat.cast_mul];exact dvd_mul_right _ _)
  have D:(p:ℤ)∣t*y+c-x:=by
    have :=Int.modEq_iff_dvd.mp L
    convert dvd_sub this (dvd_mul_right (p:ℤ) (t*Q.2-Q.1)) using 1
    ring
  obtain ⟨b,B⟩:=D
  have E:t*y+c=x+p*b:=by omega
  refine ⟨b,E,?_⟩
  rw [show t*(y+p*Q.2)+c=x+p*(t*Q.2+b) by linear_combination E] at J
  rw [Int.modEq_iff_dvd,Nat.cast_mul,show x+p*(t*Q.2+b)-(x+p*Q.1)=p*(t*Q.2+b-Q.1) by ring] at J
  exact Int.modEq_iff_dvd.mpr ((Int.mul_dvd_mul_iff_left
    (Int.natCast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)).mp J)

theorem zoom_exact (C:∀i∈V,(f i).2 ≡ y [ZMOD p]) {l:ℤ} (E:t*y+c=x+p*l) :
    pick m (fun v=>t*v+l) (zoom p f x y) (pick p (fun _=>x) f V)=
      pick (p*m) (fun v=>t*v+c) f V :=by
  rw [zoom_pick]
  unfold pick
  apply filter_congr
  intro i hi
  dsimp only
  rw [show x+p*(t*(((f i).2-y)/p)+l)=t*(f i).2+c by
    rw [mul_add,mul_left_comm (p:ℤ) t,height_eq C hi]
    linear_combination -E]

theorem lift (C:∀i∈V,(f i).2 ≡ y [ZMOD p])
    (H:Hole m k (zoom p f x y) (pick p (fun _=>x) f V) Q) :
    Hole (p*m) k f V (rise p x y Q) :=by
  intro t c A
  obtain ⟨b,B,D⟩:=descend A
  rw [←zoom_exact C B]
  exact H _ _ D

end Torus.Projection.Energy.Fill
