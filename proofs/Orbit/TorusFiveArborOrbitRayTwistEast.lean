import TorusFiveArborOrbitRayTwistClear
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}

variable {s t₁:Site c r} {o:Out c r} {d₀ d₁:Tail}


structure East (c r b:ℕ) where
  fit:c≤17^b
  back:Out c r ↪ Fin (17^b-c) × F

theorem east_room (H:r+33*c≤17^(b+1)):Nonempty (East c r b):=by
  rw [pow_succ] at H
  obtain ⟨f⟩:Nonempty (Out c r ↪ Fin (17^b-c) × F):=by
    apply Function.Embedding.nonempty_of_card_le
    simp [F,exits]
    omega
  exact ⟨⟨by omega,f⟩⟩

variable (E:East c r b)

def East.low:Site c r→Fin (17^b)
  | .inside e _=>⟨e.val,e.isLt.trans_le E.fit⟩
  | .outside o=>⟨c+(E.back o).1.val,by have :=(E.back o).1.isLt;omega⟩

def East.high:Site c r→F
  | .inside _ d=>d
  | .outside o=>(E.back o).2

def East.slot (s:Site c r):Fin (17^(b+1)):=
  ⟨(E.low s).val+17^b*(E.high s).val,by
    have H:=Nat.mul_le_mul_left (17^b) (show (E.high s).val+1≤17 from (E.high s).isLt)
    rw [mul_add,mul_one] at H
    rw [pow_succ]
    have :=(E.low s).isLt
    omega⟩

theorem East.zone (E:East c r b) (e:Fin c) (s:Site c r):
    area s=some e ↔ (E.low s).val=e.val:=by
  cases s with
  | inside h d=>simp [area,East.low,Fin.ext_iff]
  | outside o=>simp [area,East.low];omega

theorem East.both (E:East c r b) (L:E.low s=E.low t₁)
    (H:E.high s=E.high t₁):s=t₁:=by
  have K:=congrArg Fin.val L
  cases s <;> cases t₁ <;> simp [East.low,East.high] at H K ⊢
  · exact ⟨Fin.ext K,H⟩
  · omega
  · omega
  exact E.back.injective (Prod.ext (Fin.ext K) H)

theorem East.inj (E:East c r b):Function.Injective E.slot:=by
  intro s t H
  have L:=congrArg Fin.val H
  simp only [East.slot] at L
  have P:E.high s=E.high t:=by
    apply Fin.ext
    have A:=(E.low s).isLt
    have B:=(E.low t).isLt
    rcases lt_trichotomy (E.high s).val (E.high t).val with I|I|I
    · have R:=Nat.mul_le_mul_left (17^b) (show (E.high s).val+1≤(E.high t).val from I)
      rw [mul_add,mul_one] at R
      omega
    · exact I
    have R:=Nat.mul_le_mul_left (17^b) (show (E.high t).val+1≤(E.high s).val from I)
    rw [mul_add,mul_one] at R
    omega
  rw [P] at L
  exact E.both (Fin.ext (Nat.add_right_cancel L)) P

end Torus.Duplex.Twist
