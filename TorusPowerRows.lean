import TorusPowerSlope

/-! A common oval for any prime-power number of rows against a large prime. -/
namespace Torus.Tall
variable {q a p k : ℕ} {ι : Type}

theorem plane_slice [Fintype ι] {n : ℕ} (co : Nat.Coprime (q*n) (p*p)) (hp : p.Prime)
    (upper : tau p p ≤ p+1) (f : ι → Point) (cap : Cap (q*p) (n*p) f)
    (s : Finset ι) (localLine : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, Line q (n) (f i) (f j) (f l)) :
    s.card ≤ p+1 ∧ (3 ≤ s.card → Arc (s.image (fun i => xy p (f i))) ∧
        (s.image (fun i => xy p (f i))).card = s.card) := by
  classical
  have ok (i) (hi : i ∈ s) (j) (hj : j ∈ s) (l) (hl : l ∈ s)
      (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) : ¬ Line p p (f i) (f j) (f l) :=
    fun e => cap i j l ij il jl ((split co _ _ _).mpr
      ⟨localLine i hi j hj l hl,e⟩)
  constructor
  · let e := (Finset.equivFin s).symm
    have inj : Function.Injective (fun i => (e i).val) :=
      fun _ _ he => e.injective (Subtype.ext he)
    apply le_trans _ upper
    apply le_tau hp.pos
    exact ⟨fun i => f (e i), fun i j l ij il jl =>
      ok _ (e i).property _ (e j).property _ (e l).property (inj.ne ij) (inj.ne il) (inj.ne jl)⟩
  intro size
  constructor
  · intro x hx y hy z hz ne₁ ne₂ ne₃
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    rw [Ne, ← plane_det hp]
    exact ok _ hi _ hj _ hl (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  · apply Finset.card_image_of_injOn
    intro i hi j hj he
    change xy p (f i) = xy p (f j) at he
    by_contra ij
    have lt : ({i,j} : Finset ι).card < s.card := by simp [ij]; omega
    obtain ⟨l,hl,n⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
    apply ok _ hi _ hj _ hl ij (Ne.symm n.1) (Ne.symm n.2)
    rw [plane_det hp,he]
    simp [det]

/-- Total possible loss per row from removing intersections. -/
private def loss (q : ℕ) := 4 * (q - 1)

/-- For q = 2 a single row's loss suffices, via a complementary part. -/
private def deficit (q : ℕ) := if q = 2 then 4 else q * loss q

private theorem estimates (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    q < p ∧ 2 * loss q < p+1 ∧ deficit q + 3 ≤ p+1 ∧
    q * (2*(deficit q+1)+2) + deficit q < p+1 := by
  rcases range with ⟨rfl,h⟩ | ⟨h,hp⟩
  · norm_num [loss,deficit]
    omega
  · have eq : loss q + 4 = 4*q := by unfold loss; omega
    rw [deficit, ite_eq_right (by omega : q ≠ 2)]
    have h2 := Nat.mul_le_mul_right q (show 1 ≤ q by omega)
    have h3 := Nat.mul_le_mul_right (q*q) (show 1 ≤ q by omega)
    refine ⟨by nlinarith,by nlinarith,?_,?_⟩
    · nlinarith [congrArg (q * ·) eq]
    · nlinarith [congrArg (q * ·) eq,congrArg ((q*q) * ·) eq]

private def IntersectionBound (p : ℕ) : Prop :=
  ∀ A B : Finset (XY p), Arc A → Arc B → A.card = p+1 → B.card ≤ p+1 →
    3 ≤ B.card → ¬ B ⊆ A → (A ∩ B).card ≤ 2*(p+2-B.card)+2

private theorem part_sum [NeZero q] (V : Finset ι) (w : ι → ZMod q) :
    ∑ d, (part V w d).card = V.card := by
  simpa only [part,Finset.mem_univ,Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter V Finset.univ w

variable {S : ZMod q → Finset (XY p)} {R : ι → ZMod q} {G : ι → XY p}

/-- Each private row still contains nearly all of its original points. -/
private theorem private_card [NeZero q] [Fintype ι] (hp : p.Prime)
    (bound : IntersectionBound p)
    (hs : ∀ r, S r = (part Finset.univ R r).image G)
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (V : Finset ι) (hv : ∀ i, i ∈ V ↔ ∀ s, G i ∈ S s → S (R i) = S s) (r : ZMod q) :
    p + 1 ≤ (part V R r).card + loss q := by
  classical
  let T (s : ZMod q) := if S s = S r then (∅ : Finset (XY p)) else S r ∩ S s
  have card (s : ZMod q) : (T s).card ≤ 4 := by
    unfold T
    split
    · simp
    next h =>
      have ne : ¬ S s ⊆ S r := fun sub =>
        h (Finset.eq_of_subset_of_card_le sub (by rw [hc,hc]))
      have eq := bound _ _ (ha r) (ha s) (hc r) (hc s).le
        (by rw [hc]; have := hp.two_le; omega) ne
      rw [hc] at eq
      omega
  let U := (Finset.univ.erase r).biUnion T
  have small : U.card ≤ loss q := by
    simpa [U,Finset.card_erase_of_mem,loss,Nat.mul_comm] using
      Finset.card_biUnion_le_card_mul (Finset.univ.erase r) T 4 (fun s _ => card s)
  have sub : S r ⊆ (part V R r).image G ∪ U := by
    intro x hx
    have mem := hx
    rw [hs] at mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    have ir := (mem_part.mp hi).2
    by_cases vi : i ∈ V
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨i,mem_part.mpr ⟨vi,ir⟩,rfl⟩))
    rw [hv] at vi
    push Not at vi
    obtain ⟨s,hg,hne⟩ := vi
    rw [ir] at hne
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨s,Finset.mem_erase.mpr ⟨(fun e => hne (congrArg S e.symm)),Finset.mem_univ _⟩,?_⟩))
    rw [show T s = S r ∩ S s by simp [T,Ne.symm hne]]
    exact Finset.mem_inter.mpr ⟨hx,hg⟩
  exact (hc r).symm.le.trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le small)))

private theorem contained [NeZero q]
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p))
    (bound : IntersectionBound p) (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (B : Finset (XY p)) (hb : Arc B) (small : B.card ≤ p+1)
    (large : p+1 ≤ B.card + deficit q) (cov : ∀ x ∈ B, ∃ r, x ∈ S r) :
    ∃ r, B ⊆ S r := by
  classical
  have sizes := estimates range
  by_contra! h
  let A (r : ZMod q) := S r ∩ B
  have card (r : ZMod q) : (A r).card ≤ 2*(deficit q + 1)+2 := by
    exact (bound _ _ (ha r) hb (hc r) small (by omega) (h r)).trans (by omega)
  have sub : B ⊆ Finset.univ.biUnion A := by
    intro x hx
    obtain ⟨r, hr⟩ := cov x hx
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hr,hx⟩⟩
  have num := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ A _ (fun r _ => card r))
  rw [Finset.card_univ,ZMod.card] at num
  omega



private theorem total [NeZero q] {V : Finset ι}
    (rows : ∀ r, p+1 ≤ (part V R r).card + loss q) :
    q*(p+1) ≤ V.card + q * loss q := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => rows r)
  rw [Finset.sum_add_distrib (f:=fun r => (part V R r).card),part_sum] at hh
  simpa using hh

private theorem complementary {V : Finset ι}
    (h₂ : q = 2) (w : ι → ZMod q) (d : ZMod q) :
    ∃ e, (part V w d).card + (part V w e).card = V.card ∧
      ∀ i, w i = d ∨ w i = e := by
  subst q
  let e := d+1
  have ne : d ≠ e := by simp [e]
  have same : ({d,e} : Finset (ZMod 2)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [ne])
  refine ⟨e,?_,?_⟩
  · have hh := part_sum V w
    rw [← same,Finset.sum_pair ne] at hh
    exact hh
  · intro i
    have hh : w i ∈ ({d,e} : Finset (ZMod 2)) := by rw [same]; exact Finset.mem_univ _
    simpa using hh

/-- Under any partition into q parts of size at most p+1, the total deficit
bounds the individual deficits. For q=2, if one part were too small, its
complement would come from a single arc, forcing a whole other retained row
back into that small part. -/
private theorem all_large [NeZero q] {V : Finset ι} (w : ι → ZMod q)
    (rows : ∀ r, p+1 ≤ (part V R r).card + loss q) (diff : ∃ r s, S r ≠ S s)
    (small : ∀ d, (part V w d).card ≤ p+1)
    (one : ∀ d, p+1 ≤ (part V w d).card + deficit q →
      ∃ s, ∀ i ∈ part V w d, S (R i) = S s) :
    ∀ d, p+1 ≤ (part V w d).card + deficit q := by
  classical
  intro d
  have tot := total rows
  by_cases h₂ : q = 2
  · obtain ⟨e,he,choice⟩ := complementary (V:=V) h₂ w d
    by_contra! h
    obtain ⟨s,hs⟩ := one e (by
      simp only [deficit,h₂,↓reduceIte,loss] at tot h ⊢
      omega)
    obtain ⟨r, hr⟩ : ∃ r, S r ≠ S s := by
      obtain ⟨r,t,hne⟩ := diff
      by_cases rs : S r = S s
      · exact ⟨t,fun eq => hne (rs.trans eq.symm)⟩
      exact ⟨r,rs⟩
    have sub : part V R r ⊆ part V w d := by
      intro i hi
      obtain ⟨vi,ri⟩ := mem_part.mp hi
      refine mem_part.mpr ⟨vi,(choice i).resolve_right (fun iw => hr ?_)⟩
      rw [← ri]
      exact hs i (mem_part.mpr ⟨vi,iw⟩)
    have h' := (rows r).trans (Nat.add_le_add_right (Finset.card_le_card sub) _)
    rw [show loss q = deficit q by simp [h₂,loss,deficit]] at h'
    omega
  · have s := Finset.sum_le_card_nsmul (Finset.univ.erase d)
      (fun r => (part V w r).card) (p+1) (fun r _ => small r)
    rw [Finset.card_erase_of_mem (Finset.mem_univ d),Finset.card_univ,ZMod.card,
      smul_eq_mul] at s
    have delt := Finset.add_sum_erase Finset.univ (fun r => (part V w r).card)
      (Finset.mem_univ d)
    rw [part_sum] at delt
    have eq : q * (p+1) = (q-1) * (p+1) + (p+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_one_add_one (NeZero.ne q)]
    rw [deficit,ite_eq_right h₂]
    omega



private theorem congruence_step [NeZero (q^a)] (hq : q.Prime) (ha : 0 < a)
    {A : ZMod (q^a) → Finset (XY p)} (f : ι → Point) (V : Finset ι)
    (diff : ∃ i ∈ V, ∃ j ∈ V, A ((f i).1 : ZMod (q^a)) ≠ A ((f j).1 : ZMod (q^a)))
    (classify : ∀ w : ι → ZMod (q^a),
      (∀ e, ∀ i ∈ part V w e, ∀ j ∈ part V w e, ∀ l ∈ part V w e,
        Line (q^a) (q^k) (f i) (f j) (f l)) →
      ∀ i ∈ V, ∀ j ∈ V, w i = w j → A ((f i).1 : ZMod (q^a)) = A ((f j).1 : ZMod (q^a)))
    (m : ℤ)
    (base : ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD m]) :
    ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD m*q] := by
  let d : ι → ℤ := fun i => (f i).2 / m
  let r : ι → ZMod (q^a) := fun i => (f i).1
  have pair (i) (hi : i ∈ V) (j) (hj : j ∈ V) (ne : A (r i) ≠ A (r j)) :
      d i ≡ d j [ZMOD q] := by
    by_contra hn
    obtain ⟨c,hc⟩ := shift hq ha hn (r i) (r j)
    exact ne (classify _ (tilt f V m base c) i hi j hj hc)
  obtain ⟨x,hx,y,hy,ne⟩ := diff
  have all (i) (hi : i ∈ V) : d i ≡ d x [ZMOD q] := by
    by_cases h : A (r i) = A (r x)
    · exact (pair i hi y hy (h.symm ▸ ne)).trans (pair x hx y hy ne).symm
    exact pair i hi x hx h
  intro i hi j hj
  have hd := (all i hi).trans (all j hj).symm
  have he := ((hd.mul_left' (c:=m)).add_left ((f i).2 % m))
  unfold d at he
  rw [Int.emod_add_mul_ediv, show (f i).2 % m = (f j).2 % m from base i hi j hj,
    Int.emod_add_mul_ediv] at he
  exact he

theorem rigid (hq : q.Prime) (hpos : 0 < a) (hp : p.Prime)
    (range : (q^a = 2 ∧ 29 ≤ p) ∨ (2 < q^a ∧ 8*(q^a)^3 < p))
    (upper : tau p p ≤ p+1)
    (bound : ∀ A B : Finset (XY p), Arc A → Arc B → A.card = p+1 → B.card ≤ p+1 →
      3 ≤ B.card → ¬ B ⊆ A → (A ∩ B).card ≤ 2*(p+2-B.card)+2)
    {ι : Type} [Fintype ι] (f : ι → Point) (cap : Cap (q^a*p) (q^k*p) f)
    (S : ZMod (q^a) → Finset (XY p))
    (hs : ∀ r, S r = (Finset.univ.filter (fun i => ((f i).1 : ZMod (q^a)) = r)).image
      (fun i => xy p (f i)))
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1) : ∀ r s, S r = S s := by
  classical
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have lt := estimates range
  have qp := (Nat.coprime_primes hq hp).mpr ((Nat.le_self_pow hpos.ne' q).trans_lt lt.1).ne
  have co : Nat.Coprime (q^a*q^k) (p*p) :=
    ((qp.pow_left a).mul_left (qp.pow_left k)).mul_right ((qp.pow_left a).mul_left (qp.pow_left k))
  let R (i : ι) : ZMod (q^a) := (f i).1
  let G (i : ι) := xy p (f i)
  let V := Finset.univ.filter fun i => ∀ s, G i ∈ S s → S (R i) = S s
  have hv : ∀ i, i ∈ V ↔ ∀ s, G i ∈ S s → S (R i) = S s := by simp [V]
  have sizes := estimates range
  have rows := private_card (R:=R) (G:=G) hp bound hs ha hc V hv
  intro r s
  by_contra rs
  have inhabit (a) : ∃ i ∈ V, R i = a := by
    have := rows a
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (part V R a).card by omega)
    exact ⟨i,mem_part.mp hi⟩
  obtain ⟨i,vi,ri⟩ := inhabit r
  obtain ⟨j,vj,rj⟩ := inhabit s
  have diff : ∃ i ∈ V, ∃ j ∈ V, S (R i) ≠ S (R j) :=
    ⟨i,vi,j,vj,by rw [ri,rj]; exact rs⟩
  have classify (w : ι → ZMod (q^a))
      (loc : ∀ e, ∀ i ∈ part V w e, ∀ j ∈ part V w e, ∀ l ∈ part V w e,
        Line (q^a) (q^k) (f i) (f j) (f l)) :
      ∀ i ∈ V, ∀ j ∈ V, w i = w j → S (R i) = S (R j) := by
    have arcs (e) := plane_slice co hp upper f cap _ (loc e)
    have one (e) (large : p+1 ≤ (part V w e).card + deficit (q^a)) :
        ∃ a, ∀ i ∈ part V w e, S (R i) = S a := by
      obtain ⟨small,rest⟩ := arcs e
      obtain ⟨arc,card⟩ := rest (by omega)
      have cov : ∀ x ∈ (part V w e).image G, ∃ a, x ∈ S a := by
        intro x hx
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
        refine ⟨R l, ?_⟩
        rw [hs]
        exact Finset.mem_image.mpr
          ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
      obtain ⟨a,sub⟩ := contained range bound ha hc _ arc (by rw [card]; exact small)
        (by rw [card]; exact large) cov
      exact ⟨a,fun l hl => (hv l).mp (mem_part.mp hl).1 a
        (sub (Finset.mem_image.mpr ⟨l,hl,rfl⟩))⟩
    have large := all_large (S:=S) w rows ⟨r,s,rs⟩ (fun e => (arcs e).1) one
    intro x hx y hy hxy
    obtain ⟨a,eq⟩ := one (w y) (large (w y))
    exact (eq x (mem_part.mpr ⟨hx,hxy⟩)).trans (eq y (mem_part.mpr ⟨hy,rfl⟩)).symm
  have same (b : ℕ) : ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD (q^b : ℕ)] := by
    induction b with
    | zero => simp [Int.ModEq]
    | succ b ih =>
      rw [pow_succ, Nat.cast_mul]
      exact congruence_step (A:=S) (k:=k) hq hpos f V diff classify _ ih
  have flat : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, Line (q^a) (q^k) (f i) (f j) (f l) := by
    intro x hx y hy z hz
    exact ⟨(f y).1 - (f x).1,(f z).1 - (f x).1,1,0,by simp,
      by simpa using (same k y hy x hx).sub_right (f x).2,
      by simp,by simpa using (same k z hz x hx).sub_right (f x).2⟩
  have small := (plane_slice co hp upper f cap V flat).1
  have tot := total rows
  have big := Nat.mul_le_mul_right (p+1-loss (q^a)) (hq.two_le.trans (Nat.le_self_pow hpos.ne' q))
  have eq : q^a * (p+1-loss (q^a)) + q^a * loss (q^a) = q^a*(p+1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

#print axioms rigid
end Torus.Tall
