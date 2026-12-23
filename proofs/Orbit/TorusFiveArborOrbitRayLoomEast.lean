import TorusFiveArborOrbitRayLoomClear
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


structure East (q c r b:ℕ) [Fact q.Prime] where
  fit:c≤q^b
  back:Out q c r ↪ Fin (q^b-c) × ZMod q

theorem east_room (H:r+(q+(q-1))*c≤q^(b+1)):Nonempty (East q c r b):=by
  rw [pow_succ] at H
  have P:=(Fact.out:q.Prime).pos
  have K:c≤q^b:=by
    apply Nat.le_of_mul_le_mul_left _ P
    rw [add_mul] at H
    rw [mul_comm (q^b) q] at H
    omega
  obtain ⟨f⟩:Nonempty (Out q c r ↪ Fin (q^b-c) × ZMod q):=by
    apply Function.Embedding.nonempty_of_card_le
    simp [ZMod.card,exits]
    rw [Nat.sub_mul (q^b),mul_comm c q]
    rw [add_mul] at H
    omega
  exact ⟨⟨K,f⟩⟩

variable (E:East q c r b)

def East.low:Site q c r→Fin (q^b)
  | .inside e _=>⟨e.val,e.isLt.trans_le E.fit⟩
  | .outside o=>⟨c+(E.back o).1.val,by have :=(E.back o).1.isLt;omega⟩

def East.high:Site q c r→ZMod q
  | .inside _ d=>d
  | .outside o=>(E.back o).2

def East.slot (s:Site q c r):Fin (q^(b+1)):=
  ⟨(E.low s).val+q^b*(E.high s).val,by
    have H:=Nat.mul_le_mul_left (q^b) (show (E.high s).val+1≤q from ZMod.val_lt _)
    rw [mul_add,mul_one] at H
    rw [pow_succ]
    have :=(E.low s).isLt
    omega⟩

omit [Scheme q] in
theorem East.zone (E:East q c r b) (e:Fin c) (s:Site q c r):
    area s=some e ↔ (E.low s).val=e.val:=by
  cases s with
  | inside h d=>simp [area,East.low,Fin.ext_iff]
  | outside o=>simp [area,East.low];omega

omit [Scheme q] in
theorem East.both (E:East q c r b) (L:E.low s=E.low t₁)
    (H:E.high s=E.high t₁):s=t₁:=by
  have K:=congrArg Fin.val L
  cases s <;> cases t₁ <;> simp [East.low,East.high] at H K ⊢
  · exact ⟨Fin.ext K,H⟩
  · omega
  · omega
  exact E.back.injective (Prod.ext (Fin.ext K) H)

omit [Scheme q] in
theorem East.inj (E:East q c r b):Function.Injective E.slot:=by
  intro s t H
  have L:=congrArg Fin.val H
  simp only [East.slot] at L
  have P:E.high s=E.high t:=by
    apply ZMod.val_injective
    have A:=(E.low s).isLt
    have B:=(E.low t).isLt
    rcases lt_trichotomy (E.high s).val (E.high t).val with I|I|I
    · have R:=Nat.mul_le_mul_left (q^b) (show (E.high s).val+1≤(E.high t).val from I)
      rw [mul_add,mul_one] at R
      omega
    · exact I
    have R:=Nat.mul_le_mul_left (q^b) (show (E.high t).val+1≤(E.high s).val from I)
    rw [mul_add,mul_one] at R
    omega
  rw [P] at L
  exact E.both (Fin.ext (Nat.add_right_cancel L)) P

end Torus.Duplex.Loom
