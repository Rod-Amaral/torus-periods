import TorusFiveBridgeBudget
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V : Finset I} {u:ZMod q}

omit [Fintype I] in
theorem meet {i j:I} (hi : i∈V) (hj : j∈V) :
    ∃ L : Option P × P, i∈ray f V L ∧ j∈ray f V L := by
  by_cases nr : col p (f i)=col p (f j)
  · exact ⟨(none,col p (f i)),mem_filter.mpr ⟨hi,rfl⟩,mem_filter.mpr ⟨hj,nr.symm⟩⟩
  let t := (low p (f i)-low p (f j))/(col p (f i)-col p (f j))
  have g : t*(col p (f i)-col p (f j))=low p (f i)-low p (f j) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr nr)
  refine ⟨(some t,offset (some t) (f i)),mem_filter.mpr ⟨hi,rfl⟩,mem_filter.mpr ⟨hj,?_⟩⟩
  simp only [offset]
  linear_combination g

theorem Board.exclusive (h : Board q p f) (a : ∀ i∈V, low q (f i)=u) {i j} {L : Option P × P}
    (hi : i∈ray f V L) (hj : j∈ray f V L)
    (eq : cell q (f i)=cell q (f j)) (ne : i≠j) :
    ray f V L ⊆ {i,j} := by
  have gu (k) (hk : k∈ray f V L) := a k (mem_filter.mp hk).1
  intro k hk
  by_contra no
  simp only [mem_insert,mem_singleton,not_or] at no
  apply h.avoid ne (Ne.symm no.1) (Ne.symm no.2) _ (aligned hi hj hk)
  apply restore ((gu _ hj).trans (gu _ hi).symm) ((gu _ hk).trans (gu _ hi).symm)
  rw [eq]
  simp [det]

theorem Board.many_poor (h : Board q p f) (a : ∀ i∈V, low q (f i)=u) :
    V.card ≤ q*q+(poor p f V).card := by
  obtain ⟨R,sub,sz,cover⟩ := representatives q f V
  let U := V \ R
  have iv (i : U) : i.val∈V := (mem_sdiff.mp i.property).1
  have ni (i : U) : i.val∉R := (mem_sdiff.mp i.property).2
  choose j jr same using fun i : U => cover _ (iv i)
  have ne (i : U) : i.val≠j i := fun e => ni i (e.symm ▸ jr i)
  choose L li lj using fun i => meet (p:=p) (f:=f) (iv i) (sub (jr i))
  have only (i) := h.exclusive a (li i) (lj i) (same i) (ne i)
  have inj : Function.Injective L := by
    intro i k eq
    have mem : i.val∈ray f V (L k) := eq ▸ li i
    have e := only k mem
    rw [mem_insert,mem_singleton] at e
    exact Subtype.ext (e.resolve_right (fun g => ni i (g.symm ▸ jr k)))
  have inc : univ.image L ⊆ poor p f V := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact mem_filter.mpr ⟨mem_univ _,(card_le_card (only i)).trans card_le_two⟩
  have le := card_le_card inc
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,
    show U=V \ R from rfl,card_sdiff_of_subset sub] at le
  omega

theorem Board.plane_bound (h : Board q p f) (a : ∀ i∈V, low q (f i)=u) :
    (V.card-q*q)*(q-1)+(p+1)*V.card ≤ (p+1)*p*(q+1) := by
  have g : V.card-q*q ≤ (poor p f V).card := by have := h.many_poor a; omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ g) _).trans (h.budget a)

#print axioms Board.plane_bound
end Torus.Bridge
