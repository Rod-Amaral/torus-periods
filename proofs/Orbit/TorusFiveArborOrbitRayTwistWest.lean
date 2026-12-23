import TorusFiveArborOrbitRayTwistFlat
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}

variable {s t₁:Site c r} {o:Out c r} {d₀ d₁:Tail}


def chip (e:Fin c) (d:Tail):ℕ:=15*e.val+d.val

theorem chip_lt (e:Fin c) (d:Tail):chip e d<15*c:=by
  have E:=e.isLt
  have R:d.val<15:=d.isLt
  unfold chip
  omega

theorem chip_inj {d f:Tail} (H:chip e d=chip h f):e=h ∧ d=f:=by
  unfold chip at H
  have R:d.val<15:=d.isLt
  have S:f.val<15:=f.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

def paint (a:ℕ):Tone c 0→ℕ
  | .solid l _=>Fin.elim0 l
  | .focus e x=>2*e.val+2^(a+1)*x.val
  | .rest e d=>2*(c+chip e d)
  | .calm e d=>2*chip e d+1

theorem paint_lt (H:32*c≤2^(a+1)) (t:Tone c 0):paint a t<2^(a+2):=by
  rw [pow_succ 2 (a+1)]
  cases t with
  | solid l _=>exact Fin.elim0 l
  | focus e x=>
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      simp [paint] <;> omega
  | rest e d=>have :=chip_lt e d;rw [paint];omega
  | calm e d=>have :=chip_lt e d;rw [paint];omega

theorem paint_even (a:ℕ) (e:Fin c) (x:B):paint a (.focus e x)%2=0:=by
  simp [paint,pow_succ,mul_assoc,Nat.mul_mod]

theorem paint_inj (H:32*c≤2^(a+1)):Function.Injective (paint (c:=c) a):=by
  intro t s Q
  cases t <;> cases s
  all_goals try exact Fin.elim0 (by assumption)
  all_goals simp only [paint] at Q
  all_goals try omega
  all_goals try
    rename_i e d h f
    have :=chip_inj (e:=e) (h:=h) (d:=d) (f:=f) (by omega)
    rw [this.1,this.2]
  all_goals try
    rename_i e d h x
    have :=chip_lt e d
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;> simp at Q <;> omega
  all_goals try
    rename_i e x h d
    have :=chip_lt h d
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;> simp at Q <;> omega
  rename_i e x h y
  rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
    rcases bits (by decide:(0:B)≠1) y with rfl|rfl <;>
      simp at Q ⊢ <;> omega

end Torus.Duplex.Twist
