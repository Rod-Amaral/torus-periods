import TorusFiveArborOrbitRayTriadClear
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


set_option maxHeartbeats 1400000

noncomputable def chip {α:Type} [Fintype α] (e:Fin c) (d:α):ℕ:=
  (Fintype.equivFin (Fin c×α) (e,d)).val

theorem chip_lt {α:Type} [Fintype α] (e:Fin c) (d:α):
    chip e d<c*Fintype.card α:=by
  simpa only [chip,Fintype.card_prod,Fintype.card_fin] using
    (Fintype.equivFin (Fin c×α) (e,d)).isLt

theorem chip_inj {α:Type} [Fintype α] {d f:α} (H:chip e d=chip h f):
    e=h ∧ d=f:=by
  exact Prod.mk.inj ((Fintype.equivFin (Fin c×α)).injective (Fin.ext H))

omit [Scheme q] in
theorem chip_rest (e:Fin c) (d:Tail q):chip e d<q*c:=by
  have H:=chip_lt e d
  rw [tail_size,mul_comm] at H
  exact H.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem chip_calm (e:Fin c) (d:Quiet q):chip e d<q*c:=by
  have H:=chip_lt e d
  rw [quiet_size,mul_comm] at H
  exact H.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le ..))

noncomputable def paint (a:ℕ):Tone q c 0→ℕ
  | .solid l _=>Fin.elim0 l
  | .focus e x=>2*e.val+2^a*x.val
  | .rest e d=>2*(c+chip e d)
  | .calm e d=>2*chip e d+1

theorem four (x:C):x=0 ∨ x=1 ∨ x=2 ∨ x=3:=by revert x;decide +kernel

theorem paint_lt (H:4*(q*c)≤2^a) (t:Tone q c 0):paint a t<2^(a+2):=by
  have Y:=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
  rw [pow_succ 2 (a+1),pow_succ]
  cases t with
  | solid l _=>exact Fin.elim0 l
  | focus e x=>
    rcases four x with rfl|rfl|rfl|rfl <;>
      simp [paint] <;> omega
  | rest e d=>have :=chip_rest e d;rw [paint];omega
  | calm e d=>have :=chip_calm e d;rw [paint];omega

theorem paint_even (H:4*(q*c)≤2^a) (e:Fin c) (x:C):paint (q:=q) a (.focus e x)%2=0:=by
  cases a with
  | zero=>
    have :=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
    have :=e.isLt
    rw [pow_zero] at H
    omega
  | succ a=>simp [paint,pow_succ,mul_assoc,Nat.mul_mod]

theorem paint_inj (H:4*(q*c)≤2^a):Function.Injective (paint (q:=q) (c:=c) a):=by
  have Y:=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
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
    first | have :=chip_rest e d | have :=chip_calm e d
    rcases four x with rfl|rfl|rfl|rfl <;> simp at Q <;> omega
  all_goals try
    rename_i e x h d
    first | have :=chip_rest h d | have :=chip_calm h d
    rcases four x with rfl|rfl|rfl|rfl <;> simp at Q <;> omega
  rename_i e x h y
  rcases four x with rfl|rfl|rfl|rfl <;>
    rcases four y with rfl|rfl|rfl|rfl <;>
      simp at Q ⊢ <;> omega

end Torus.Duplex.Triad
