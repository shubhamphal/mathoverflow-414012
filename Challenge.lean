module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Data.Sym.Sym2

@[expose] public section
namespace Mathoverflow414012
open CategoryTheory Limits Idempotents Opposite
universe u v u₁ v₁ u₂ v₂
def IsPresheafCategory (E : Type u₁) [Category.{u} E] : Prop :=
  ∃ (K : Type u) (_ : SmallCategory K), Nonempty (E ≌ (Kᵒᵖ ⥤ Type u))
def IsTiny {E : Type u₁} [Category.{u} E] (T : E) : Prop :=
  PreservesColimitsOfSize.{u, u} (coyoneda.obj (op T))
def IsSmallTinyGenerator {E : Type u₁} [Category.{u} E] {ι : Type u} (G : ι → E) : Prop :=
  (∀ i : ι, IsTiny.{u} (G i)) ∧
    ∀ ⦃X Y : E⦄ (f : X ⟶ Y),
      (∀ i : ι, Function.Bijective (fun g : G i ⟶ X ↦ g ≫ f)) → IsIso f
theorem isPresheafCategory_iff_cocomplete_and_tinyGenerator
    (E : Type u₁) [Category.{u} E] :
    IsPresheafCategory.{u} E ↔
      HasColimitsOfSize.{u, u} E ∧
        ∃ (ι : Type u) (G : ι → E), IsSmallTinyGenerator.{u} G := by
  sorry
theorem presheaf_isTiny_iff_retract_yoneda {K : Type u} [SmallCategory K]
    (P : Kᵒᵖ ⥤ Type u) :
    IsTiny.{u} P ↔ ∃ k : K, Nonempty (Retract P (yoneda.obj k)) := by
  sorry
theorem isPresheafCategory_tiny_small_skeleton {E : Type u₁} [Category.{u} E]
    (hE : IsPresheafCategory.{u} E) :
    IsIdempotentComplete E ∧
      ∃ (I : Type u) (T : I → E),
        (∀ i : I, IsTiny.{u} (T i)) ∧
          ∀ X : E, IsTiny.{u} X → ∃ i : I, Nonempty (X ≅ T i) := by
  sorry
theorem presheaf_equivalence_iff_karoubi_equivalence
    (K₁ K₂ : Type u) [SmallCategory K₁] [SmallCategory K₂] :
    Nonempty ((K₁ᵒᵖ ⥤ Type u) ≌ (K₂ᵒᵖ ⥤ Type u)) ↔
      Nonempty (Karoubi K₁ ≌ Karoubi K₂) := by
  sorry
structure PresheafGrothendieck {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) where
  base : B
  fiber : (D.obj base)ᵒᵖ ⥤ Type u
structure PresheafGrothendieck.Hom {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
    (P Q : PresheafGrothendieck D) where
  base : P.base ⟶ Q.base
  fiber : P.fiber ⟶ (D.map base).toFunctor.op ⋙ Q.fiber
instance instCategoryPresheafGrothendieck {B : Type u₁} [Category.{v₁} B]
    (D : B ⥤ Cat.{u, u}) : Category.{max v₁ u} (PresheafGrothendieck D) where
  Hom := PresheafGrothendieck.Hom
  id P :=
    { base := 𝟙 P.base
      fiber := eqToHom (congrArg (fun φ : D.obj P.base ⟶ D.obj P.base ↦
        φ.toFunctor.op ⋙ P.fiber) (D.map_id P.base).symm) }
  comp {P _ R} f g :=
    { base := f.base ≫ g.base
      fiber := f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
        eqToHom (congrArg (fun φ : D.obj P.base ⟶ D.obj R.base ↦
          φ.toFunctor.op ⋙ R.fiber) (D.map_comp f.base g.base).symm) }
  id_comp {P Q} f :=
    let k {X Y : Cat.{u, u}} (F : Yᵒᵖ ⥤ Type u) (φ : X ⟶ Y) := φ.toFunctor.op ⋙ F
    (Category.id_comp f.base).rec (motive := fun b e ↦
      ∀ w, (eqToHom (congrArg (k P.fiber) (D.map_id P.base).symm) ≫
        Functor.whiskerLeft (D.map (𝟙 P.base)).toFunctor.op f.fiber ≫
        eqToHom (congrArg (k Q.fiber) (D.map_comp (𝟙 P.base) f.base).symm)) ≫
        eqToHom (congrArg (k Q.fiber) (congrArg D.map e)) = w →
      PresheafGrothendieck.Hom.mk (𝟙 P.base ≫ f.base) _ = ⟨b, w⟩)
      (fun _ hw ↦ congrArg _ ((Category.comp_id _).symm.trans hw)) f.fiber
      (((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (eqToHom_trans _ _))))).trans
        ((D.map_id P.base).symm.rec (motive := fun ψ (q : 𝟙 (D.obj P.base) = ψ) ↦
          ∀ p : k Q.fiber (ψ ≫ D.map f.base) = k Q.fiber (D.map f.base),
            eqToHom (congrArg (k P.fiber) q) ≫ Functor.whiskerLeft ψ.toFunctor.op f.fiber ≫
              eqToHom p = f.fiber)
          (fun _ ↦ NatTrans.ext rfl) _))
  comp_id {_ Q} f :=
    let k {X Y : Cat.{u, u}} (F : Yᵒᵖ ⥤ Type u) (φ : X ⟶ Y) := φ.toFunctor.op ⋙ F
    (Category.comp_id f.base).rec (motive := fun b e ↦
      ∀ w, (f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op
        (eqToHom (congrArg (k Q.fiber) (D.map_id Q.base).symm)) ≫
        eqToHom (congrArg (k Q.fiber) (D.map_comp f.base (𝟙 Q.base)).symm)) ≫
        eqToHom (congrArg (k Q.fiber) (congrArg D.map e)) = w →
      PresheafGrothendieck.Hom.mk (f.base ≫ 𝟙 Q.base) _ = ⟨b, w⟩)
      (fun _ hw ↦ congrArg _ ((Category.comp_id _).symm.trans hw)) f.fiber
      (((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (eqToHom_trans _ _))))).trans
        ((D.map_id Q.base).symm.rec (motive := fun ψ (q : 𝟙 (D.obj Q.base) = ψ) ↦
          ∀ p : k Q.fiber (D.map f.base ≫ ψ) = k Q.fiber (D.map f.base),
            f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op
              (eqToHom (congrArg (k Q.fiber) q)) ≫ eqToHom p = f.fiber)
          (fun _ ↦ NatTrans.ext rfl) _))
  assoc {P Q R S} f g h :=
    let k {X Y : Cat.{u, u}} (F : Yᵒᵖ ⥤ Type u) (φ : X ⟶ Y) := φ.toFunctor.op ⋙ F
    let ep : k S.fiber ((D.map f.base ≫ D.map g.base) ≫ D.map h.base) =
        k S.fiber (D.map (f.base ≫ g.base ≫ h.base)) :=
      congrArg (k S.fiber) ((congrArg (· ≫ D.map h.base) (D.map_comp f.base g.base).symm).trans
        ((D.map_comp (f.base ≫ g.base) h.base).symm.trans
          (congrArg D.map (Category.assoc f.base g.base h.base))))
    let s1 : ∀ (ψ : D.obj P.base ⟶ D.obj R.base) (q : D.map f.base ≫ D.map g.base = ψ)
        (p : k S.fiber (ψ ≫ D.map h.base) = k S.fiber (D.map (f.base ≫ g.base ≫ h.base))),
        (f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
          eqToHom (congrArg (k R.fiber) q)) ≫
          Functor.whiskerLeft ψ.toFunctor.op h.fiber ≫ eqToHom p =
        f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
          Functor.whiskerLeft (D.map f.base ≫ D.map g.base).toFunctor.op h.fiber ≫ eqToHom ep :=
      fun _ q ↦ q.rec (fun _ ↦ NatTrans.ext (funext fun x ↦
        ((Category.assoc _ _ _).trans (congrArg (f.fiber.app x ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (g.fiber.app _ ≫ ·) (Category.id_comp _)))))))
    let s2 : ∀ (χ : D.obj Q.base ⟶ D.obj S.base) (r : D.map g.base ≫ D.map h.base = χ)
        (p : k S.fiber (D.map f.base ≫ χ) = k S.fiber (D.map (f.base ≫ g.base ≫ h.base))),
        f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op
          (g.fiber ≫ Functor.whiskerLeft (D.map g.base).toFunctor.op h.fiber ≫
            eqToHom (congrArg (k S.fiber) r)) ≫ eqToHom p =
        f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
          Functor.whiskerLeft (D.map f.base ≫ D.map g.base).toFunctor.op h.fiber ≫ eqToHom ep :=
      fun _ r ↦ r.rec (fun _ ↦ NatTrans.ext (funext fun x ↦
        congrArg (f.fiber.app x ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (g.fiber.app _ ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (h.fiber.app _ ≫ ·) (Category.id_comp _)))))))
    (Category.assoc f.base g.base h.base).rec (motive := fun b e ↦
      ∀ w, ((f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
        eqToHom (congrArg (k R.fiber) (D.map_comp f.base g.base).symm)) ≫
        Functor.whiskerLeft (D.map (f.base ≫ g.base)).toFunctor.op h.fiber ≫
        eqToHom (congrArg (k S.fiber) (D.map_comp (f.base ≫ g.base) h.base).symm)) ≫
        eqToHom (congrArg (k S.fiber) (congrArg D.map e)) = w →
      PresheafGrothendieck.Hom.mk ((f.base ≫ g.base) ≫ h.base) _ = ⟨b, w⟩)
      (fun _ hw ↦ congrArg _ ((Category.comp_id _).symm.trans hw)) _
      ((((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (eqToHom_trans _ _))))).trans
        (s1 _ (D.map_comp f.base g.base).symm _)).trans
        (s2 _ (D.map_comp g.base h.base).symm
          (congrArg (k S.fiber) (D.map_comp f.base (g.base ≫ h.base)).symm)).symm)
def PresheafGrothendieck.proj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) :
    PresheafGrothendieck D ⥤ B where
  obj P := P.base
  map f := f.base
def IsFibredEquivalence {B : Type u₁} [Category.{v₁} B]
    {E₁ : Type u₂} [Category.{v₂} E₁] {E₂ : Type u} [Category.{v} E₂]
    (p₁ : E₁ ⥤ B) (p₂ : E₂ ⥤ B) (Φ : E₁ ≌ E₂) : Prop :=
  Nonempty (Φ.functor ⋙ p₂ ≅ p₁)
structure Collage (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (_π : I ⥤ (Cᵒᵖ ⥤ Type u)) where
  val : C ⊕ I
inductive Collage.Hom {C : Type u} [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : Collage C π → Collage C π → Type u
  | inl {c₁ c₂ : C} (f : c₁ ⟶ c₂) : Collage.Hom π ⟨Sum.inl c₁⟩ ⟨Sum.inl c₂⟩
  | het {c : C} {i : I} (s : (π.obj i).obj (op c)) : Collage.Hom π ⟨Sum.inl c⟩ ⟨Sum.inr i⟩
  | inr {i₁ i₂ : I} (m : i₁ ⟶ i₂) : Collage.Hom π ⟨Sum.inr i₁⟩ ⟨Sum.inr i₂⟩
instance instSmallCategoryCollage (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : SmallCategory (Collage C π) where
  Hom := Collage.Hom π
  id
    | ⟨Sum.inl c⟩ => .inl (𝟙 c)
    | ⟨Sum.inr i⟩ => .inr (𝟙 i)
  comp
    | .inl f, .inl g => .inl (f ≫ g)
    | .inl f, .het s => .het ((π.obj _).map f.op s)
    | .het s, .inr m => .het ((π.map m).app _ s)
    | .inr m, .inr n => .inr (m ≫ n)
  id_comp
    | .inl f => congrArg Collage.Hom.inl (Category.id_comp f)
    | .het s => congrArg Collage.Hom.het (ConcreteCategory.congr_hom ((π.obj _).map_id _) s)
    | .inr m => congrArg Collage.Hom.inr (Category.id_comp m)
  comp_id
    | .inl f => congrArg Collage.Hom.inl (Category.comp_id f)
    | .het s => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom (NatTrans.congr_app (π.map_id _) _) s)
    | .inr m => congrArg Collage.Hom.inr (Category.comp_id m)
  assoc
    | .inl f, .inl g, .inl h => congrArg Collage.Hom.inl (Category.assoc f g h)
    | .inl f, .inl g, .het s => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom ((π.obj _).map_comp g.op f.op) s)
    | .inl f, .het s, .inr m => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom ((π.map m).naturality f.op) s)
    | .het s, .inr m, .inr n => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom (NatTrans.congr_app (π.map_comp m n) _) s).symm
    | .inr m, .inr n, .inr k => congrArg Collage.Hom.inr (Category.assoc m n k)
def collageInl (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : C ⥤ Collage C π where
  obj c := ⟨Sum.inl c⟩
  map f := Collage.Hom.inl f
def collageRestrict (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : ((Collage C π)ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (collageInl C π).op
def displayedFamilial {B : Type u₁} [Category.{u} B] {I : Type u} [SmallCategory I]
    (π : I ⥤ B) : B ⥤ Cat.{u, u} where
  obj X := Cat.of (CostructuredArrow π X)
  map f := (CostructuredArrow.map f).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ CostructuredArrow.map_id)
    (fun a₁ a₂ m ↦ CostructuredArrow.hom_ext _ _
      ((Category.id_comp m.left).symm.trans
        ((congrArg (· ≫ m.left)
          (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (𝟙 _)).obj a₁ = b) ↦
            (eqToHom hb).left = eqToHom (congrArg Comma.left hb)) rfl
            (CostructuredArrow.map_id (f := a₁))).symm).trans
          ((Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·)
              (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (𝟙 _)).obj a₂ = b) ↦
                (eqToHom hb.symm).left = eqToHom (congrArg Comma.left hb.symm)) rfl
                (CostructuredArrow.map_id (f := a₂))).symm).trans
              (Category.assoc _ _ _)))))))
  map_comp f g := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ CostructuredArrow.map_comp)
    (fun a₁ a₂ m ↦ CostructuredArrow.hom_ext _ _
      ((Category.id_comp m.left).symm.trans
        ((congrArg (· ≫ m.left)
          (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (f ≫ g)).obj a₁ = b) ↦
            (eqToHom hb).left = eqToHom (congrArg Comma.left hb)) rfl
            (CostructuredArrow.map_comp (f := f) (f' := g) (h := a₁))).symm).trans
          ((Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·)
              (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (f ≫ g)).obj a₂ = b) ↦
                (eqToHom hb.symm).left = eqToHom (congrArg Comma.left hb.symm)) rfl
                (CostructuredArrow.map_comp (f := f) (f' := g) (h := a₂))).symm).trans
              (Category.assoc _ _ _)))))))
def karoubiCatFunctor : Cat.{u, u} ⥤ Cat.{u, u} where
  obj A := Cat.of (Karoubi A)
  map F :=
    ({ obj := fun P ↦
         ⟨F.toFunctor.obj P.X, F.toFunctor.map P.p,
           (F.toFunctor.map_comp P.p P.p).symm.trans (congrArg F.toFunctor.map P.idem)⟩
       map := fun {P Q} φ ↦
         ⟨F.toFunctor.map φ.f,
           ((congrArg (F.toFunctor.map P.p ≫ ·) (F.toFunctor.map_comp φ.f Q.p).symm).trans
             (F.toFunctor.map_comp P.p (φ.f ≫ Q.p)).symm).trans
             (congrArg F.toFunctor.map φ.comm)⟩
       map_id := fun _ ↦ rfl
       map_comp := fun {_ _ _} φ ψ ↦
         Karoubi.hom_ext _ _ (F.toFunctor.map_comp φ.f ψ.f) } :
      Karoubi _ ⥤ Karoubi _).toCatHom
def emptyFiberObj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) (X : B) :
    PresheafGrothendieck D :=
  ⟨X, (Functor.const (D.obj X)ᵒᵖ).obj PEmpty⟩
def unitFiberObj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) (X : B) :
    PresheafGrothendieck D :=
  ⟨X, (Functor.const (D.obj X)ᵒᵖ).obj PUnit⟩
def fiberYonedaObj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) (X : B) (d : D.obj X) :
    PresheafGrothendieck D :=
  ⟨X, yoneda.obj d⟩
def genericComparison {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u})
    {X₀ W Y : B} (d₀ : D.obj X₀) (g : W ⟶ Y) (e : D.obj W)
    (p : (u : X₀ ⟶ W) × ((D.map u).toFunctor.obj d₀ ⟶ e)) :
    (f : X₀ ⟶ Y) × ((D.map f).toFunctor.obj d₀ ⟶ (D.map g).toFunctor.obj e) :=
  ⟨p.1 ≫ g,
    eqToHom (congrArg (fun φ : D.obj X₀ ⟶ D.obj Y ↦ φ.toFunctor.obj d₀)
      (D.map_comp p.1 g)) ≫ (D.map g).toFunctor.map p.2⟩
def IsGenericElement {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    (X₀ : B) (d₀ : D.obj X₀) : Prop :=
  ∀ ⦃W Y : B⦄ (g : W ⟶ Y) (e : D.obj W),
    Function.Bijective (genericComparison D d₀ g e)
theorem collage_presheaf_fibredEquivalence (C : Type u) [SmallCategory C]
    {I : Type u} [SmallCategory I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) :
    ∃ Φ : PresheafGrothendieck (displayedFamilial π) ≌ ((Collage C π)ᵒᵖ ⥤ Type u),
      IsFibredEquivalence (PresheafGrothendieck.proj (displayedFamilial π))
        (collageRestrict C π) Φ := by
  sorry
theorem presheafGrothendieck_cocomplete_and_tripleAdjunction
    {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
    (D : B ⥤ Cat.{u, u}) :
    HasColimitsOfSize.{u, u} (PresheafGrothendieck D) ∧
      ∃ (L R : B ⥤ PresheafGrothendieck D),
        (∀ X : B, L.obj X = emptyFiberObj D X) ∧
        (∀ X : B, R.obj X = unitFiberObj D X) ∧
        L.Full ∧ L.Faithful ∧ R.Full ∧ R.Faithful ∧
        Nonempty (L ⊣ PresheafGrothendieck.proj D) ∧
        Nonempty (PresheafGrothendieck.proj D ⊣ R) := by
  sorry
theorem presheafGrothendieck_karoubi_fibredEquivalence
    {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) :
    ∃ Φ : PresheafGrothendieck D ≌ PresheafGrothendieck (D ⋙ karoubiCatFunctor),
      IsFibredEquivalence (PresheafGrothendieck.proj D)
        (PresheafGrothendieck.proj (D ⋙ karoubiCatFunctor)) Φ := by
  sorry
theorem presheafGrothendieck_isTiny_classification
    {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
    (D : B ⥤ Cat.{u, u}) :
    (∀ X₀ : B, IsTiny.{u} (emptyFiberObj D X₀) ↔ IsTiny.{u} X₀) ∧
    (∀ (X₀ : B) (d₀ : D.obj X₀),
      IsTiny.{u} (fiberYonedaObj D X₀ d₀) ↔ IsGenericElement D X₀ d₀) ∧
    (∀ T : PresheafGrothendieck D, IsTiny.{u} T →
      (Nonempty (T ≅ emptyFiberObj D T.base) ∧ IsTiny.{u} T.base) ∨
        ∃ d₀ : D.obj T.base, Nonempty (Retract T (fiberYonedaObj D T.base d₀))) := by
  sorry
structure DisplayedFamilialPresentation {B : Type u₁} [Category.{u} B]
    (D : B ⥤ Cat.{u, u}) : Type (max u₁ (u + 1)) where
  Idx : Type u
  [instCategoryIdx : SmallCategory Idx]
  arity : Idx ⥤ B
  equiv : ∀ X : B, CostructuredArrow arity X ≌ D.obj X
  mapIso : ∀ ⦃X Y : B⦄ (f : X ⟶ Y),
    (equiv X).functor ⋙ (D.map f).toFunctor ≅ CostructuredArrow.map f ⋙ (equiv Y).functor
  mapIso_id : ∀ (X : B) (a : CostructuredArrow arity X),
    (mapIso (𝟙 X)).hom.app a =
      eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj X ↦
        φ.toFunctor.obj ((equiv X).functor.obj a)) (D.map_id X)) ≫
        (equiv X).functor.map (eqToHom CostructuredArrow.map_id.symm)
  mapIso_comp : ∀ ⦃X Y Z : B⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (a : CostructuredArrow arity X),
    (mapIso (f ≫ g)).hom.app a =
      eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj Z ↦
        φ.toFunctor.obj ((equiv X).functor.obj a)) (D.map_comp f g)) ≫
        (D.map g).toFunctor.map ((mapIso f).hom.app a) ≫
        (mapIso g).hom.app ((CostructuredArrow.map f).obj a) ≫
        (equiv Z).functor.map (eqToHom CostructuredArrow.map_comp.symm)
instance instSmallCategoryPresentationIdx {B : Type u₁} [Category.{u} B]
    {D : B ⥤ Cat.{u, u}} (P : DisplayedFamilialPresentation D) : SmallCategory P.Idx :=
  P.instCategoryIdx
def IsStreetDiscreteFibration {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (q : A ⥤ B) : Prop :=
  q.Faithful ∧
    ∀ (a₂ : A) ⦃j₁ : B⦄ (m : j₁ ⟶ q.obj a₂),
      (∃ (a₁ : A) (σ : q.obj a₁ ≅ j₁) (α : a₁ ⟶ a₂), q.map α = σ.hom ≫ m) ∧
        ∀ (a₁ a₁' : A) (σ : q.obj a₁ ≅ j₁) (σ' : q.obj a₁' ≅ j₁)
          (α : a₁ ⟶ a₂) (α' : a₁' ⟶ a₂),
          q.map α = σ.hom ≫ m → q.map α' = σ'.hom ≫ m →
            ∃ τ : a₁ ≅ a₁', τ.hom ≫ α' = α ∧ q.map τ.hom = σ.hom ≫ σ'.inv
inductive EssentialFiberRel {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) (X : B) :
    ((a : D.obj X) × ((D.map (hT.from X)).toFunctor.obj a ≅ j)) →
    ((a : D.obj X) × ((D.map (hT.from X)).toFunctor.obj a ≅ j)) → Prop
  | mk {p₁ p₂ : (a : D.obj X) × ((D.map (hT.from X)).toFunctor.obj a ≅ j)}
      (τ : p₁.1 ≅ p₂.1)
      (comm : (D.map (hT.from X)).toFunctor.map τ.hom ≫ p₂.2.hom = p₁.2.hom) :
      EssentialFiberRel D hT j X p₁ p₂
def EssentialFiber {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) (X : B) : Type u :=
  Quot (EssentialFiberRel D hT j X)
def essentialFiberMap {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) {X Y : B} (f : X ⟶ Y) :
    EssentialFiber D hT j X → EssentialFiber D hT j Y :=
  Quot.lift
    (fun p ↦ Quot.mk (EssentialFiberRel D hT j Y)
      ⟨(D.map f).toFunctor.obj p.1,
        eqToIso (congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p.1)
          ((D.map_comp f (hT.from Y)).symm.trans
            (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))) ≪≫ p.2⟩)
    (fun p₁ p₂ h ↦
      EssentialFiberRel.casesOn h fun τ comm ↦
        Quot.sound (EssentialFiberRel.mk ((D.map f).toFunctor.mapIso τ)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ p₂.2.hom)
              (@Eq.rec (D.obj X ⟶ D.obj T) (D.map f ≫ D.map (hT.from Y))
                (fun ψ (hψ : D.map f ≫ D.map (hT.from Y) = ψ) ↦
                  (D.map (hT.from Y)).toFunctor.map ((D.map f).toFunctor.map τ.hom) ≫
                    eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p₂.1) hψ) =
                  eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p₁.1) hψ) ≫
                    ψ.toFunctor.map τ.hom)
                ((Category.comp_id _).trans (Category.id_comp _).symm) (D.map (hT.from X))
                ((D.map_comp f (hT.from Y)).symm.trans
                  (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X)))))).trans
              ((Category.assoc _ _ _).trans (congrArg _ comm))))))
def essentialFiberFunctor {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) : B ⥤ Type u where
  obj X := EssentialFiber D hT j X
  map f := TypeCat.ofHom (essentialFiberMap D hT j f)
  map_id X := ConcreteCategory.hom_ext _ _ fun q ↦
    Quot.inductionOn (motive := fun r ↦
      (TypeCat.ofHom (essentialFiberMap D hT j (𝟙 X))) r =
        (𝟙 (EssentialFiber D hT j X)) r) q fun p ↦
      Quot.sound (EssentialFiberRel.mk
        (eqToIso (congrArg (fun φ : D.obj X ⟶ D.obj X ↦ φ.toFunctor.obj p.1) (D.map_id X)))
        (congrArg (· ≫ p.2.hom) (eqToHom_map (D.map (hT.from X)).toFunctor
          (congrArg (fun φ : D.obj X ⟶ D.obj X ↦ φ.toFunctor.obj p.1) (D.map_id X)))))
  map_comp {X Y Z} f g := ConcreteCategory.hom_ext _ _ fun q ↦
    Quot.inductionOn (motive := fun r ↦
      (TypeCat.ofHom (essentialFiberMap D hT j (f ≫ g))) r =
        (TypeCat.ofHom (essentialFiberMap D hT j f) ≫
          TypeCat.ofHom (essentialFiberMap D hT j g)) r) q fun p ↦
    let hf : (D.map (hT.from Y)).toFunctor.obj ((D.map f).toFunctor.obj p.1) =
        (D.map (hT.from X)).toFunctor.obj p.1 :=
      congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p.1)
        ((D.map_comp f (hT.from Y)).symm.trans
          (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))
    let hg : (D.map (hT.from Z)).toFunctor.obj
        ((D.map g).toFunctor.obj ((D.map f).toFunctor.obj p.1)) =
        (D.map (hT.from Y)).toFunctor.obj ((D.map f).toFunctor.obj p.1) :=
      congrArg (fun φ : D.obj Y ⟶ D.obj T ↦ φ.toFunctor.obj ((D.map f).toFunctor.obj p.1))
        ((D.map_comp g (hT.from Z)).symm.trans
          (congrArg D.map (hT.hom_ext (g ≫ hT.from Z) (hT.from Y))))
    let hfg := congrArg (fun φ : D.obj X ⟶ D.obj Z ↦ φ.toFunctor.obj p.1) (D.map_comp f g)
    Quot.sound (EssentialFiberRel.mk (eqToIso hfg)
      ((congrArg (· ≫ (eqToHom hg ≫ eqToHom hf ≫ p.2.hom))
        (eqToHom_map (D.map (hT.from Z)).toFunctor hfg)).trans
        ((eqToHom_trans_assoc _ hg (eqToHom hf ≫ p.2.hom)).trans
          (eqToHom_trans_assoc _ hf p.2.hom))))
def IsPraStreetFibration {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : Prop :=
  ∃ (T : B) (hT : IsTerminal T),
    (∀ X : B, IsStreetDiscreteFibration (D.map (hT.from X)).toFunctor) ∧
      ∀ j : D.obj T, (essentialFiberFunctor D hT j).IsCorepresentable
def HasSmallGenericGenerator {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : Prop :=
  ∃ (ι : Type u) (X : ι → B) (d : ∀ i : ι, D.obj (X i)),
    (∀ i : ι, IsGenericElement D (X i) (d i)) ∧
      ∀ (Y : B) (e : D.obj Y),
        ∃ (i : ι) (f : X i ⟶ Y), Nonempty ((D.map f).toFunctor.obj (d i) ≅ e)
def IsStrictDiscreteFibration {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (q : A ⥤ B) : Prop :=
  ∀ (a₂ : A) ⦃j₁ : B⦄ (m : j₁ ⟶ q.obj a₂),
    (∃ (a₁ : A) (h : q.obj a₁ = j₁) (α : a₁ ⟶ a₂), q.map α = eqToHom h ≫ m) ∧
      ∀ (a₁ a₁' : A) (h : q.obj a₁ = j₁) (h' : q.obj a₁' = j₁)
        (α : a₁ ⟶ a₂) (α' : a₁' ⟶ a₂),
        q.map α = eqToHom h ≫ m → q.map α' = eqToHom h' ≫ m →
          ∃ h₀ : a₁ = a₁', eqToHom h₀ ≫ α' = α
def terminalSliceFunctor {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) : B ⥤ Over (Cat.of (D.obj T)) where
  obj X := Over.mk (D.map (hT.from X))
  map {X Y} f := Over.homMk (D.map f)
    ((D.map_comp f (hT.from Y)).symm.trans
      (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))
  map_id X := Over.OverMorphism.ext (D.map_id X)
  map_comp f g := Over.OverMorphism.ext (D.map_comp f g)
def IsStrictlyDisplayedFamilial {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (π : I ⥤ B), Nonempty (displayedFamilial π ≅ D)
def discreteCatFunctor : Type u ⥤ Cat.{u, u} where
  obj S := Cat.of (Discrete S)
  map f := (Discrete.functor fun s ↦ Discrete.mk (f s)).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl)
    (fun ⟨_⟩ ⟨_⟩ _ ↦ (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl)
    (fun ⟨_⟩ ⟨_⟩ _ ↦ (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _))
def familialFunctor {B : Type u₁} [Category.{u} B] {I : Type u} (A : I → B) : B ⥤ Type u where
  obj X := (i : I) × (A i ⟶ X)
  map f := TypeCat.ofHom fun p ↦ ⟨p.1, p.2 ≫ f⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun p ↦
    congrArg (Sigma.mk (β := fun i ↦ A i ⟶ X) p.1) (Category.comp_id p.2)
  map_comp {_ _ _} f g := ConcreteCategory.hom_ext _ _ fun p ↦
    congrArg (Sigma.mk p.1) (Category.assoc p.2 f g).symm
def IsFamiliallyRepresentable {B : Type u₁} [Category.{u} B] (G : B ⥤ Type u) : Prop :=
  ∃ (I : Type u) (A : I → B), Nonempty (familialFunctor A ≅ G)
theorem mathoverflow_414012 {C : Type u} [SmallCategory C]
    (D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}) :
    let P₁ : Prop := IsPresheafCategory.{u} (PresheafGrothendieck D)
    let P₂ : Prop := ∃ (I : Type u) (_ : SmallCategory I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)),
      IsIdempotentComplete I ∧
        ∃ Φ : PresheafGrothendieck D ≌ ((Collage C π)ᵒᵖ ⥤ Type u),
          IsFibredEquivalence (PresheafGrothendieck.proj D) (collageRestrict C π) Φ
    let P₃ : Prop := Nonempty (DisplayedFamilialPresentation (D ⋙ karoubiCatFunctor))
    let P₄ : Prop := IsPraStreetFibration (D ⋙ karoubiCatFunctor)
    let P₅ : Prop := HasSmallGenericGenerator (D ⋙ karoubiCatFunctor)
    (P₁ ↔ P₂) ∧ (P₂ ↔ P₃) ∧ (P₃ ↔ P₄) ∧ (P₄ ↔ P₅) := by
  sorry
theorem mathoverflow_414012_idempotentComplete {C : Type u} [SmallCategory C]
    (D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}) (hD : ∀ X : Cᵒᵖ ⥤ Type u, IsIdempotentComplete (D.obj X)) :
    let P₁ : Prop := IsPresheafCategory.{u} (PresheafGrothendieck D)
    let P₃ : Prop := Nonempty (DisplayedFamilialPresentation D)
    let P₄ : Prop := IsPraStreetFibration D
    let P₅ : Prop := HasSmallGenericGenerator D
    (P₁ ↔ P₃) ∧ (P₃ ↔ P₄) ∧ (P₄ ↔ P₅) := by
  sorry
theorem strictly_displayedFamilial_iff_pra_and_strictDiscreteFibration
    {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
    {T : B} (hT : IsTerminal T) (D : B ⥤ Cat.{u, u}) :
    (IsStrictlyDisplayedFamilial D ↔
      (terminalSliceFunctor D hT).IsRightAdjoint ∧
        ∀ X : B, IsStrictDiscreteFibration (D.map (hT.from X)).toFunctor) ∧
    (IsStrictlyDisplayedFamilial D →
      ∀ ⦃X Y : B⦄ (f : X ⟶ Y), IsStrictDiscreteFibration (D.map f).toFunctor) := by
  sorry
theorem discrete_presheafGrothendieck_iff_familiallyRepresentable
    {C : Type u} [SmallCategory C] (G : (Cᵒᵖ ⥤ Type u) ⥤ Type u) :
    IsPresheafCategory.{u} (PresheafGrothendieck (G ⋙ discreteCatFunctor)) ↔
      IsFamiliallyRepresentable G := by
  sorry
theorem presheafGrothendieck_arbitrary_base_iff {B : Type u₁} [Category.{u} B]
    [HasColimitsOfSize.{u, u} B] (D : B ⥤ Cat.{u, u}) :
    (IsPresheafCategory.{u} (PresheafGrothendieck D) ↔
      IsPresheafCategory.{u} B ∧
        Nonempty (DisplayedFamilialPresentation (D ⋙ karoubiCatFunctor))) ∧
    (IsPresheafCategory.{u} B →
      (Nonempty (DisplayedFamilialPresentation (D ⋙ karoubiCatFunctor)) ↔
        IsPraStreetFibration (D ⋙ karoubiCatFunctor)) ∧
      (IsPraStreetFibration (D ⋙ karoubiCatFunctor) ↔
        HasSmallGenericGenerator (D ⋙ karoubiCatFunctor))) := by
  sorry
structure ClovenIndexedCategory (B : Type u₁) [Category.{u} B] :
    Type (max u₁ (u₂ + 1) (u + 1)) where
  Fiber : B → Type u₂
  [instCategoryFiber : ∀ X : B, Category.{u} (Fiber X)]
  pullback : ∀ ⦃X Y : B⦄, (X ⟶ Y) → (Fiber Y ⥤ Fiber X)
  pullbackId : ∀ X : B, 𝟭 (Fiber X) ≅ pullback (𝟙 X)
  pullbackComp : ∀ ⦃X Y Z : B⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
    pullback g ⋙ pullback f ≅ pullback (f ≫ g)
  left_unitality : ∀ ⦃X Y : B⦄ (f : X ⟶ Y) (M : Fiber Y),
    (pullbackId X).hom.app ((pullback f).obj M) ≫ (pullbackComp (𝟙 X) f).hom.app M =
      eqToHom (congrArg (fun g : X ⟶ Y ↦ (pullback g).obj M) (Category.id_comp f).symm)
  right_unitality : ∀ ⦃X Y : B⦄ (f : X ⟶ Y) (M : Fiber Y),
    (pullback f).map ((pullbackId Y).hom.app M) ≫ (pullbackComp f (𝟙 Y)).hom.app M =
      eqToHom (congrArg (fun g : X ⟶ Y ↦ (pullback g).obj M) (Category.comp_id f).symm)
  associativity : ∀ ⦃W X Y Z : B⦄ (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (M : Fiber Z),
    (pullback f).map ((pullbackComp g h).hom.app M) ≫ (pullbackComp f (g ≫ h)).hom.app M =
      (pullbackComp f g).hom.app ((pullback h).obj M) ≫
        (pullbackComp (f ≫ g) h).hom.app M ≫
        eqToHom (congrArg (fun k : W ⟶ Z ↦ (pullback k).obj M) (Category.assoc f g h))
instance instCategoryClovenFiber {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) (X : B) : Category.{u} (F.Fiber X) :=
  F.instCategoryFiber X
structure IndexedGrothendieck {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) : Type (max u₁ u₂) where
  base : B
  fiber : F.Fiber base
structure IndexedGrothendieck.Hom {B : Type u₁} [Category.{u} B]
    {F : ClovenIndexedCategory.{u, u₁, u₂} B} (P Q : IndexedGrothendieck F) : Type u where
  base : P.base ⟶ Q.base
  fiber : P.fiber ⟶ (F.pullback base).obj Q.fiber
instance instCategoryIndexedGrothendieck {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) :
    Category.{u} (IndexedGrothendieck F) where
  Hom := IndexedGrothendieck.Hom
  id P := ⟨𝟙 P.base, (F.pullbackId P.base).hom.app P.fiber⟩
  comp φ ψ := ⟨φ.base ≫ ψ.base,
    φ.fiber ≫ (F.pullback φ.base).map ψ.fiber ≫ (F.pullbackComp φ.base ψ.base).hom.app _⟩
  id_comp {P Q} φ := (fun {a b : P.base ⟶ Q.base} {u : P.fiber ⟶ (F.pullback a).obj Q.fiber}
        {v : P.fiber ⟶ (F.pullback b).obj Q.fiber} (e : a = b)
        (k : u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) e) = v) ↦
      e.rec (motive := fun c d ↦ ∀ w,
          u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) d) = w →
          IndexedGrothendieck.Hom.mk a u = ⟨c, w⟩)
        (fun _ k' ↦ congrArg (IndexedGrothendieck.Hom.mk a)
          ((Category.comp_id u).symm.trans k')) v k) (Category.id_comp φ.base)
    (((Category.assoc _ _ _).trans
      (congrArg ((F.pullbackId P.base).hom.app P.fiber ≫ ·) (Category.assoc _ _ _))).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((F.pullbackId P.base).hom.naturality φ.fiber).symm)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (φ.fiber ≫ ·)
            (((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (F.left_unitality φ.base Q.fiber))).trans
              ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans
            (Category.comp_id φ.fiber)))))
  comp_id {P Q} φ := (fun {a b : P.base ⟶ Q.base} {u : P.fiber ⟶ (F.pullback a).obj Q.fiber}
        {v : P.fiber ⟶ (F.pullback b).obj Q.fiber} (e : a = b)
        (k : u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) e) = v) ↦
      e.rec (motive := fun c d ↦ ∀ w,
          u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) d) = w →
          IndexedGrothendieck.Hom.mk a u = ⟨c, w⟩)
        (fun _ k' ↦ congrArg (IndexedGrothendieck.Hom.mk a)
          ((Category.comp_id u).symm.trans k')) v k) (Category.comp_id φ.base)
    (((Category.assoc _ _ _).trans
      (congrArg (φ.fiber ≫ ·)
        (((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (F.right_unitality φ.base Q.fiber)))).trans
          ((eqToHom_trans _ _).trans (eqToHom_refl _ _))))).trans
      (Category.comp_id φ.fiber))
  assoc {P _ Y Z} φ ψ θ := (fun {a b : P.base ⟶ Z.base} {u : P.fiber ⟶ (F.pullback a).obj Z.fiber}
        {v : P.fiber ⟶ (F.pullback b).obj Z.fiber} (e : a = b)
        (k : u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Z.fiber) e) = v) ↦
      e.rec (motive := fun c d ↦ ∀ w,
          u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Z.fiber) d) = w →
          IndexedGrothendieck.Hom.mk a u = ⟨c, w⟩)
        (fun _ k' ↦ congrArg (IndexedGrothendieck.Hom.mk a)
          ((Category.comp_id u).symm.trans k')) v k)
    (Category.assoc φ.base ψ.base θ.base)
    (let a1 := (F.pullbackComp φ.base ψ.base).hom.app ((F.pullback θ.base).obj Z.fiber)
     let a2 := (F.pullbackComp (φ.base ≫ ψ.base) θ.base).hom.app Z.fiber
     let b1 := (F.pullback φ.base).map ((F.pullbackComp ψ.base θ.base).hom.app Z.fiber)
     let b2 := (F.pullbackComp φ.base (ψ.base ≫ θ.base)).hom.app Z.fiber
     let e0 := eqToHom (congrArg (fun k ↦ (F.pullback k).obj Z.fiber)
       (Category.assoc φ.base ψ.base θ.base))
     let a1' := (F.pullbackComp φ.base ψ.base).hom.app Y.fiber
     let pψ := (F.pullback φ.base).map ψ.fiber
     let pθ := (F.pullback φ.base).map ((F.pullback ψ.base).map θ.fiber)
     let qθ := (F.pullback (φ.base ≫ ψ.base)).map θ.fiber
     have hcoh : b1 ≫ b2 = a1 ≫ a2 ≫ e0 := F.associativity φ.base ψ.base θ.base Z.fiber
     have hnat : pθ ≫ a1 ≫ a2 ≫ e0 = a1' ≫ qθ ≫ a2 ≫ e0 :=
       (Category.assoc pθ a1 (a2 ≫ e0)).symm.trans
         ((congrArg (· ≫ (a2 ≫ e0)) ((F.pullbackComp φ.base ψ.base).hom.naturality θ.fiber)).trans
           (Category.assoc a1' qθ (a2 ≫ e0)))
     have hmid : (F.pullback φ.base).map (ψ.fiber ≫ (F.pullback ψ.base).map θ.fiber ≫
           (F.pullbackComp ψ.base θ.base).hom.app Z.fiber) ≫ b2 = pψ ≫ a1' ≫ qθ ≫ a2 ≫ e0 :=
       ((congrArg (· ≫ b2) ((F.pullback φ.base).map_comp ψ.fiber _)).trans
         (Category.assoc pψ _ b2)).trans (congrArg (pψ ≫ ·)
           (((congrArg (· ≫ b2) ((F.pullback φ.base).map_comp _ _)).trans
             (Category.assoc pθ b1 b2)).trans ((congrArg (pθ ≫ ·) hcoh).trans hnat)))
     (Category.assoc (φ.fiber ≫ pψ ≫ a1') (qθ ≫ a2) e0).trans
       ((Category.assoc φ.fiber (pψ ≫ a1') ((qθ ≫ a2) ≫ e0)).trans
         (congrArg (φ.fiber ≫ ·) ((Category.assoc pψ a1' ((qθ ≫ a2) ≫ e0)).trans
           ((congrArg (pψ ≫ ·) (congrArg (a1' ≫ ·) (Category.assoc qθ a2 e0))).trans
             hmid.symm)))))
def IndexedGrothendieck.proj {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) : IndexedGrothendieck F ⥤ B where
  obj P := P.base
  map φ := φ.base
def IsStrictInitialObj {A : Type u₁} [Category.{v₁} A] (Z : A) : Prop :=
  Nonempty (IsInitial Z) ∧ ∀ ⦃X : A⦄ (f : X ⟶ Z), IsIso f
def IsEssentialStrictInitialBifibration {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) : Prop :=
  (∀ X : B, HasColimitsOfSize.{u, u} (F.Fiber X)) ∧
  (∀ X : B, ∃ Z : F.Fiber X, IsStrictInitialObj Z) ∧
  (∀ ⦃X Y : B⦄ (f : X ⟶ Y),
    (F.pullback f).IsRightAdjoint ∧ PreservesColimitsOfSize.{u, u} (F.pullback f))
theorem essentialStrictInitialBifibration_isPresheafCategory_iff
    {C : Type u} [SmallCategory C] (F : ClovenIndexedCategory.{u, u + 1, u₂} (Cᵒᵖ ⥤ Type u))
    (hF : IsEssentialStrictInitialBifibration F) :
    (IsPresheafCategory.{u} (IndexedGrothendieck F) ↔
      ∃ (I : Type u) (_ : SmallCategory I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)),
        IsIdempotentComplete I ∧
          ∃ Φ : IndexedGrothendieck F ≌ PresheafGrothendieck (displayedFamilial π),
            IsFibredEquivalence (IndexedGrothendieck.proj F)
              (PresheafGrothendieck.proj (displayedFamilial π)) Φ) ∧
    (IsPresheafCategory.{u} (IndexedGrothendieck F) →
      ∀ X : Cᵒᵖ ⥤ Type u, IsPresheafCategory.{u} (F.Fiber X)) := by
  sorry
structure RetractiveOver (X : Type u) : Type (u + 1) where
  carrier : Type u
  proj : carrier → X
  sec : X → carrier
  sec_proj : ∀ x : X, proj (sec x) = x
structure RetractiveOver.Hom {X : Type u} (M N : RetractiveOver X) : Type u where
  val : M.carrier → N.carrier
  proj_comp : ∀ m : M.carrier, N.proj (val m) = M.proj m
  sec_comp : ∀ x : X, val (M.sec x) = N.sec x
instance instCategoryRetractiveOver (X : Type u) : Category.{u} (RetractiveOver X) where
  Hom := RetractiveOver.Hom
  id M := ⟨id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨fun m ↦ g.val (f.val m),
    fun m ↦ (g.proj_comp (f.val m)).trans (f.proj_comp m),
    fun x ↦ (congrArg g.val (f.sec_comp x)).trans (g.sec_comp x)⟩
def retractiveIndexedCategory : ClovenIndexedCategory.{u, u + 1, u + 1} (Type u) :=
  let hExt : ∀ {X : Type u} {M N : RetractiveOver X} {f g : M ⟶ N},
      (∀ m : M.carrier, f.val m = g.val m) → f = g := fun {X M N f g} h ↦
    RetractiveOver.Hom.casesOn (motive := fun f' ↦ f'.val = g.val → f' = g) f
      (fun u hu₁ hu₂ ↦ RetractiveOver.Hom.casesOn
        (motive := fun g' ↦ u = g'.val → RetractiveOver.Hom.mk u hu₁ hu₂ = g') g
        (fun v hv₁ hv₂ huv ↦ Eq.rec (motive := fun (w : M.carrier → N.carrier) (_ : u = w) ↦
            ∀ (hw₁ : ∀ m, N.proj (w m) = M.proj m) (hw₂ : ∀ x, w (M.sec x) = N.sec x),
              RetractiveOver.Hom.mk u hu₁ hu₂ = RetractiveOver.Hom.mk w hw₁ hw₂)
          (fun _ _ ↦ rfl) huv hv₁ hv₂)) (funext h)
  { Fiber := RetractiveOver
    pullback := fun {X Y} f ↦
      { obj := fun M ↦
          { carrier := { p : X × M.carrier // M.proj p.2 = f p.1 }
            proj := fun p ↦ p.1.1
            sec := fun x ↦ ⟨(x, M.sec (f x)), M.sec_proj (f x)⟩
            sec_proj := fun _ ↦ rfl }
        map := fun α ↦
          { val := fun p ↦ ⟨(p.1.1, α.val p.1.2), (α.proj_comp p.1.2).trans p.2⟩
            proj_comp := fun _ ↦ rfl
            sec_comp := fun x ↦ Subtype.ext (Prod.ext rfl (α.sec_comp (f x))) } }
    pullbackId := fun X ↦ NatIso.ofComponents
      (fun M ↦
        { hom := RetractiveOver.Hom.mk (fun m ↦ ⟨(M.proj m, m), rfl⟩) (fun _ ↦ rfl)
            (fun x ↦ Subtype.ext (Prod.ext (M.sec_proj x) rfl))
          inv := RetractiveOver.Hom.mk (fun p ↦ p.1.2) (fun p ↦ p.2) (fun _ ↦ rfl)
          hom_inv_id := rfl
          inv_hom_id := hExt fun p ↦ Subtype.ext (Prod.ext p.2 rfl) })
      (fun α ↦ hExt fun m ↦ Subtype.ext (Prod.ext (α.proj_comp m) rfl))
    pullbackComp := fun {X Y Z} f g ↦ NatIso.ofComponents
      (fun M ↦
        { hom := RetractiveOver.Hom.mk
            (fun p : { r : X × { q : Y × M.carrier // M.proj q.2 = g q.1 } // r.2.1.1 = f r.1 } ↦
              ⟨(p.1.1, p.1.2.1.2), p.1.2.2.trans (congrArg g p.2)⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
          inv := RetractiveOver.Hom.mk
            (fun q : { s : X × M.carrier // M.proj s.2 = g (f s.1) } ↦
              ⟨(q.1.1, ⟨(f q.1.1, q.1.2), q.2⟩), rfl⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
          hom_inv_id := hExt fun p :
              { r : X × { q : Y × M.carrier // M.proj q.2 = g q.1 } // r.2.1.1 = f r.1 } ↦
            Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext p.2.symm rfl)))
          inv_hom_id := rfl })
      (fun _ ↦ hExt fun _ ↦ rfl)
    left_unitality := fun ⦃_ _⦄ _ _ ↦ hExt fun _ ↦ rfl
    right_unitality := fun ⦃_ _⦄ _ _ ↦ hExt fun _ ↦ rfl
    associativity := fun ⦃_ _ _ _⦄ _ _ _ _ ↦ hExt fun _ ↦ rfl }
theorem retractiveIndexedCategory_strictInitial_sharp :
    let F := retractiveIndexedCategory.{u}
    (∀ X : Type u,
      HasLimitsOfSize.{u, u} (F.Fiber X) ∧
        HasColimitsOfSize.{u, u} (F.Fiber X)) ∧
    (∀ ⦃X Y : Type u⦄ (f : X ⟶ Y),
      (F.pullback f).IsRightAdjoint ∧ (F.pullback f).IsLeftAdjoint ∧
        PreservesColimitsOfSize.{u, u} (F.pullback f)) ∧
    IsPresheafCategory.{u} (IndexedGrothendieck F) ∧
    (∀ X : Type u, Nonempty X → ¬ IsPresheafCategory.{u} (F.Fiber X)) := by
  sorry
theorem discrete_contravariant_elements_isPresheafCategory_iff
    {C : Type u} [SmallCategory C] (S : (Cᵒᵖ ⥤ Type u)ᵒᵖ ⥤ Type u) :
    IsPresheafCategory.{u} S.Elementsᵒᵖ ↔ S.IsRepresentable := by
  sorry
def IsDirectGrading {K : Type u} [SmallCategory K] {n : ℕ} (deg : K → Fin n) : Prop :=
  ∀ ⦃x y : K⦄ (f : x ⟶ y), deg x ≤ deg y ∧ (deg x = deg y → ∃ h : x = y, f = eqToHom h)
def IsDirectOfHeight (n : ℕ) (K : Type u) [SmallCategory K] : Prop :=
  ∃ deg : K → Fin n, IsDirectGrading deg
def IsStrictDiscrete (K : Type u) [SmallCategory K] : Prop :=
  ∀ ⦃x y : K⦄ (f : x ⟶ y), ∃ h : x = y, f = eqToHom h
def IsFiniteSmallCategory (K : Type u) [SmallCategory K] : Prop :=
  Finite K ∧ ∀ x y : K, Finite (x ⟶ y)
structure Codiscrete (X : Type u) : Type u where
  val : X
instance instSmallCategoryCodiscrete (X : Type u) : SmallCategory (Codiscrete X) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
def codiscreteCatFunctor : Type u ⥤ Cat.{u, u} where
  obj X := Cat.of (Codiscrete X)
  map f := ({ obj := fun x ↦ ⟨f x.val⟩, map := fun _ ↦ PUnit.unit } :
    Codiscrete _ ⥤ Codiscrete _).toCatHom
theorem collage_direct_and_finite_iff {C : Type u} [SmallCategory C]
    {I : Type u} [SmallCategory I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) (n : ℕ) :
    ((∃ deg : Collage C π → Fin (n + 1),
        IsDirectGrading deg ∧
          (∀ c : C, (deg ⟨Sum.inl c⟩).val = 0) ∧
          (∀ i : I, 1 ≤ (deg ⟨Sum.inr i⟩).val)) ↔
      IsStrictDiscrete C ∧ IsDirectOfHeight n I) ∧
    ((∀ i : I, ∃ c : C, Nonempty ((π.obj i).obj (op c))) →
      ∀ deg : Collage C π → Fin (n + 1),
        IsDirectGrading deg → (∀ c : C, (deg ⟨Sum.inl c⟩).val = 0) →
        ∀ i : I, 1 ≤ (deg ⟨Sum.inr i⟩).val) ∧
    (∀ (m : ℕ) (K : Type u) [SmallCategory K],
      IsDirectOfHeight m K → IsIdempotentComplete K) ∧
    (IsFiniteSmallCategory (Collage C π) ↔
      IsFiniteSmallCategory C ∧ IsFiniteSmallCategory I ∧
        ∀ (i : I) (c : C), Finite ((π.obj i).obj (op c))) ∧
    (IsStrictDiscrete C → Finite C →
      ((∀ (i : I) (c : C), Finite ((π.obj i).obj (op c))) ↔
        PreservesFilteredColimitsOfSize.{u, u} (displayedFamilial π))) := by
  sorry
theorem direct_derivative_collage_equivalence {K : Type u} [SmallCategory K] {n : ℕ}
    (deg : K → Fin (n + 1)) (hdeg : IsDirectGrading deg) :
    ∃ (K₀ K₁ : Type u) (_ : SmallCategory K₀) (_ : SmallCategory K₁)
      (π : K₁ ⥤ (K₀ᵒᵖ ⥤ Type u)),
      IsStrictDiscrete K₀ ∧
      IsDirectOfHeight n K₁ ∧
      Nonempty (K ≌ Collage K₀ π) ∧
      Nonempty ((Kᵒᵖ ⥤ Type u) ≌ PresheafGrothendieck (displayedFamilial π)) := by
  sorry
def elementExtension {C : Type u} [SmallCategory C] (D₀ : C ⥤ Cat.{u, u}) :
    (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} where
  obj X := Cat.of (Grothendieck ((CategoryOfElements.π X).leftOp ⋙ D₀))
  map {X Y} f :=
    ({ obj := fun z ↦ ⟨op ((CategoryOfElements.map f).obj z.base.unop), z.fiber⟩
       map := fun m ↦ ⟨((CategoryOfElements.map f).map m.base.unop).op, m.fiber⟩
       map_id := fun _ ↦ Grothendieck.ext _ _ rfl (Category.id_comp _)
       map_comp := fun _ _ ↦ Grothendieck.ext _ _ rfl
         ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))) } :
      Grothendieck ((CategoryOfElements.π X).leftOp ⋙ D₀) ⥤
        Grothendieck ((CategoryOfElements.π Y).leftOp ⋙ D₀)).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ m ↦
    ((Grothendieck.ext _ _ rfl (Category.id_comp _)).trans (Category.comp_id m).symm).trans
      (Category.id_comp (m ≫ 𝟙 _)).symm))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
    ((Grothendieck.ext _ _ rfl (Category.id_comp _)).trans (Category.comp_id _).symm).trans
      (Category.id_comp _).symm))
theorem elementExtension_presheaf_and_naive_conjecture_false :
    (∀ {C : Type u} [SmallCategory C] (D₀ : C ⥤ Cat.{u, u}),
      let π : Grothendieck D₀ ⥤ (Cᵒᵖ ⥤ Type u) := Grothendieck.forget D₀ ⋙ yoneda
      Nonempty (displayedFamilial π ≅ elementExtension D₀) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) (elementExtension D₀)) ∧
      IsPresheafCategory.{u} (PresheafGrothendieck (elementExtension D₀)) ∧
      (∃ Φ : PresheafGrothendieck (elementExtension D₀) ≌ ((Collage C π)ᵒᵖ ⥤ Type u),
        IsFibredEquivalence (PresheafGrothendieck.proj (elementExtension D₀))
          (collageRestrict C π) Φ)) ∧
    (let C := Discrete PUnit.{u + 1}
     let D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} :=
       (evaluation Cᵒᵖ (Type u)).obj (op ⟨PUnit.unit⟩) ⋙ discreteCatFunctor
     PreservesColimitsOfSize.{u, u} D ∧
     PreservesLimitsOfSize.{u, u} D ∧
     IsPresheafCategory.{u} (PresheafGrothendieck D) ∧
     ¬ Nonempty (PresheafGrothendieck D ≌ ((Grothendieck (yoneda ⋙ D))ᵒᵖ ⥤ Type u))) := by
  sorry
inductive CospanRel (X : WalkingCospanᵒᵖ ⥤ Type u) :
    X.obj (op .left) ⊕ X.obj (op .right) →
    X.obj (op .left) ⊕ X.obj (op .right) → Prop
  | glue (s : X.obj (op .one)) :
      CospanRel X (Sum.inl (X.map WalkingCospan.Hom.inl.op s))
        (Sum.inr (X.map WalkingCospan.Hom.inr.op s))
def CospanPi0 (X : WalkingCospanᵒᵖ ⥤ Type u) : Type u :=
  Quot (CospanRel X)
def cospanPi0Map {X Y : WalkingCospanᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    CospanPi0 X → CospanPi0 Y :=
  Quot.lift
    (Sum.elim
      (fun a ↦ Quot.mk (CospanRel Y) (Sum.inl (f.app (op .left) a)))
      (fun b ↦ Quot.mk (CospanRel Y) (Sum.inr (f.app (op .right) b))))
    (fun _ _ h ↦
      CospanRel.casesOn h fun s ↦
        (congrArg (fun a ↦ Quot.mk (CospanRel Y) (Sum.inl a))
          (ConcreteCategory.congr_hom (f.naturality WalkingCospan.Hom.inl.op) s)).trans
          ((Quot.sound (CospanRel.glue (f.app (op .one) s))).trans
            (congrArg (fun b ↦ Quot.mk (CospanRel Y) (Sum.inr b))
              (ConcreteCategory.congr_hom
                (f.naturality WalkingCospan.Hom.inr.op) s).symm)))
def cospanPi0Functor : (WalkingCospanᵒᵖ ⥤ Type u) ⥤ Type u where
  obj := CospanPi0
  map f := TypeCat.ofHom (cospanPi0Map f)
  map_id _ := ConcreteCategory.hom_ext _ _
    (Quot.ind fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl))
  map_comp _ _ := ConcreteCategory.hom_ext _ _
    (Quot.ind fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl))
def cospanPi0Cat : (WalkingCospanᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} :=
  cospanPi0Functor.{u} ⋙ discreteCatFunctor.{u}
theorem cospanPi0Cat_preservesColimits_not_presheafCategory :
    cospanPi0Cat.{u}.IsLeftAdjoint ∧
    PreservesColimitsOfSize.{u, u} cospanPi0Cat.{u} ∧
    (∀ X : WalkingCospanᵒᵖ ⥤ Type u, IsIdempotentComplete (cospanPi0Cat.{u}.obj X)) ∧
    (∀ ⦃X Y : WalkingCospanᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      IsStrictDiscreteFibration (cospanPi0Cat.{u}.map f).toFunctor) ∧
    Nonempty (uliftYoneda.{u} ⋙ cospanPi0Cat.{u} ≅
      (Functor.const WalkingCospan).obj (Cat.of (Discrete PUnit.{u + 1}))) ∧
    ¬ IsPresheafCategory.{u} (PresheafGrothendieck cospanPi0Cat.{u}) := by
  sorry
theorem not_cocontinuous_implies_isPresheafCategory :
    ¬ ∀ (C : Type u) [SmallCategory C] (D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}),
        PreservesColimitsOfSize.{u, u} D →
          IsPresheafCategory.{u} (PresheafGrothendieck D) := by
  sorry
inductive HomBipartite (X : Type u) : Type u
  | src : HomBipartite X
  | tgt : HomBipartite X
instance instSmallCategoryHomBipartite (X : Type u) : SmallCategory (HomBipartite X) where
  Hom
    | .src, .src => PUnit
    | .src, .tgt => X
    | .tgt, .src => PEmpty
    | .tgt, .tgt => PUnit
  id
    | .src => PUnit.unit
    | .tgt => PUnit.unit
  comp {a b c} f g :=
    match a, b, c, f, g with
    | .src, .src, .src, _, _ => PUnit.unit
    | .src, .src, .tgt, _, x => x
    | .src, .tgt, .tgt, x, _ => x
    | .tgt, .tgt, .tgt, _, _ => PUnit.unit
    | .tgt, .src, _, f, _ => PEmpty.elim f
    | _, .tgt, .src, _, g => PEmpty.elim g
  id_comp {a b} f :=
    match a, b, f with
    | .src, .src, .unit => rfl
    | .src, .tgt, _ => rfl
    | .tgt, .tgt, .unit => rfl
    | .tgt, .src, f => PEmpty.elim f
  comp_id {a b} f :=
    match a, b, f with
    | .src, .src, .unit => rfl
    | .src, .tgt, _ => rfl
    | .tgt, .tgt, .unit => rfl
    | .tgt, .src, f => PEmpty.elim f
  assoc {a b c d} f g h :=
    match a, b, c, d, f, g, h with
    | .src, .src, .src, .src, _, _, _ => rfl
    | .src, .src, .src, .tgt, _, _, _ => rfl
    | .src, .src, .tgt, .tgt, _, _, _ => rfl
    | .src, .tgt, .tgt, .tgt, _, _, _ => rfl
    | .tgt, .tgt, .tgt, .tgt, _, _, _ => rfl
    | .tgt, .src, _, _, f, _, _ => PEmpty.elim f
    | _, .tgt, .src, _, _, g, _ => PEmpty.elim g
    | _, _, .tgt, .src, _, _, h => PEmpty.elim h
def homBipartiteCat : Type u ⥤ Cat.{u, u} where
  obj X := Cat.of (HomBipartite X)
  map {X Y} f :=
    ({ obj := fun a ↦ match a with | .src => .src | .tgt => .tgt
       map := fun {a b} m ↦
         match a, b, m with
         | .src, .src, _ => PUnit.unit
         | .src, .tgt, x => f x
         | .tgt, .tgt, _ => PUnit.unit
         | .tgt, .src, m => PEmpty.elim m
       map_id := fun a ↦ HomBipartite.casesOn a rfl rfl
       map_comp := fun {a b c} m₁ m₂ ↦
         match a, b, c, m₁, m₂ with
         | .src, .src, .src, _, _ => rfl
         | .src, .src, .tgt, _, _ => rfl
         | .src, .tgt, .tgt, _, _ => rfl
         | .tgt, .tgt, .tgt, _, _ => rfl
         | .tgt, .src, _, m₁, _ => PEmpty.elim m₁
         | _, .tgt, .src, _, m₂ => PEmpty.elim m₂ } :
      HomBipartite X ⥤ HomBipartite Y).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun a ↦ HomBipartite.casesOn a rfl rfl)
    (fun a b m ↦
      match a, b, m with
      | .src, .src, .unit => rfl
      | .src, .tgt, _ => rfl
      | .tgt, .tgt, .unit => rfl
      | .tgt, .src, m => PEmpty.elim m))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun a ↦ HomBipartite.casesOn a rfl rfl)
    (fun a b m ↦
      match a, b, m with
      | .src, .src, .unit => rfl
      | .src, .tgt, _ => rfl
      | .tgt, .tgt, .unit => rfl
      | .tgt, .src, m => PEmpty.elim m))
def sym2TypeFunctor : Type u ⥤ Type u where
  obj := Sym2
  map f := TypeCat.ofHom (Sym2.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ (congrFun Sym2.map_id')
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z ↦ (@Sym2.map_map _ _ _ g f z).symm
def sym2DiscreteCat : Type u ⥤ Cat.{u, u} :=
  sym2TypeFunctor.{u} ⋙ discreteCatFunctor.{u}
noncomputable def finsetTypeFunctor : Type u ⥤ Type u where
  obj := Finset
  map {X Y} f := TypeCat.ofHom fun s ↦ @Finset.image X Y (Classical.decEq Y) f s
  map_id X := ConcreteCategory.hom_ext _ _ fun s ↦
    let _ := Classical.decEq X; s.image_id
  map_comp {_ Y Z} f g := ConcreteCategory.hom_ext _ _ fun s ↦
    let _ := Classical.decEq Y; let _ := Classical.decEq Z
    (s.image_image (g := g) (f := f)).symm
noncomputable def finsetDiscreteCat : Type u ⥤ Cat.{u, u} :=
  finsetTypeFunctor.{u} ⋙ discreteCatFunctor.{u}
structure Z2SquareGroupoid (X : Type u) : Type u where
  pair : X × X
def z2SwapAct {X : Type u} (b : Bool) (p : X × X) : X × X :=
  Bool.casesOn b p p.swap
instance instSmallCategoryZ2SquareGroupoid (X : Type u) :
    SmallCategory (Z2SquareGroupoid X) where
  Hom p q := ULift.{u} { b : Bool // z2SwapAct b p.pair = q.pair }
  id _ := ULift.up ⟨false, rfl⟩
  comp f g := ULift.up ⟨xor f.down.1 g.down.1,
    (Bool.casesOn
      (motive := fun b₁ ↦ ∀ b₂, z2SwapAct (xor b₁ b₂) _ = z2SwapAct b₂ (z2SwapAct b₁ _))
      f.down.1 (fun b₂ ↦ Bool.casesOn b₂ rfl rfl)
      (fun b₂ ↦ Bool.casesOn b₂ rfl (Prod.swap_swap _).symm) g.down.1).trans
      ((congrArg (z2SwapAct g.down.1) f.down.2).trans g.down.2)⟩
  id_comp f := congr_arg ULift.up (Subtype.ext (Bool.false_xor f.down.1))
  comp_id f := congr_arg ULift.up (Subtype.ext (Bool.xor_false f.down.1))
  assoc f g h := congr_arg ULift.up (Subtype.ext (Bool.xor_assoc f.down.1 g.down.1 h.down.1))
def z2ActionGroupoidCat : Type u ⥤ Cat.{u, u} where
  obj X := Cat.of (Z2SquareGroupoid X)
  map {X Y} f :=
    ({ obj := fun p ↦ ⟨(f p.pair.1, f p.pair.2)⟩
       map := fun {p _} m ↦ ULift.up ⟨m.down.1,
         (Bool.casesOn (motive := fun b ↦
           z2SwapAct b (f p.pair.1, f p.pair.2) =
             (f (z2SwapAct b p.pair).1, f (z2SwapAct b p.pair).2)) m.down.1 rfl rfl).trans
           (congrArg (fun r : X × X ↦ (f r.1, f r.2)) m.down.2)⟩
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ rfl } : Z2SquareGroupoid X ⥤ Z2SquareGroupoid Y).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ m ↦ congr_arg ULift.up (Subtype.ext
      ((Bool.xor_false m.down.1).symm.trans (Bool.false_xor (xor m.down.1 false)).symm))))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ m ↦ congr_arg ULift.up (Subtype.ext
      ((Bool.xor_false m.down.1).symm.trans (Bool.false_xor (xor m.down.1 false)).symm))))
theorem sharp_independence_counterexamples {T : Type u} (hT : IsTerminal T) :
    (codiscreteCatFunctor.{u}.IsRightAdjoint ∧
      (terminalSliceFunctor codiscreteCatFunctor.{u} hT).IsRightAdjoint ∧
      (∀ X : Type u, IsIdempotentComplete (codiscreteCatFunctor.{u}.obj X)) ∧
      (∀ X : Type u,
        IsStreetDiscreteFibration (codiscreteCatFunctor.{u}.map (hT.from X)).toFunctor) ∧
      ¬ IsStrictDiscreteFibration
        (codiscreteCatFunctor.{u}.map (hT.from (ULift.{u} Bool))).toFunctor ∧
      ¬ (∀ j : codiscreteCatFunctor.{u}.obj T,
        (essentialFiberFunctor codiscreteCatFunctor.{u} hT j).IsCorepresentable) ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck codiscreteCatFunctor.{u})) ∧
    ((terminalSliceFunctor homBipartiteCat.{u} hT).IsRightAdjoint ∧
      (∀ j : homBipartiteCat.{u}.obj T,
        (essentialFiberFunctor homBipartiteCat.{u} hT j).IsCorepresentable) ∧
      PreservesFilteredColimitsOfSize.{u, u} homBipartiteCat.{u} ∧
      (∀ X : Type u, IsDirectOfHeight 2 (homBipartiteCat.{u}.obj X) ∧
        IsIdempotentComplete (homBipartiteCat.{u}.obj X)) ∧
      ¬ IsStreetDiscreteFibration
        (homBipartiteCat.{u}.map (hT.from (ULift.{u} Bool))).toFunctor ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck homBipartiteCat.{u})) ∧
    ((∀ ⦃X Y : Type u⦄ (f : X ⟶ Y),
        IsStrictDiscreteFibration (sym2DiscreteCat.{u}.map f).toFunctor) ∧
      PreservesFilteredColimitsOfSize.{u, u} sym2DiscreteCat.{u} ∧
      ¬ IsFamiliallyRepresentable sym2TypeFunctor.{u} ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck sym2DiscreteCat.{u})) ∧
    ((∀ ⦃X Y : Type u⦄ (f : X ⟶ Y),
        IsStrictDiscreteFibration (finsetDiscreteCat.{u}.map f).toFunctor) ∧
      PreservesFilteredColimitsOfSize.{u, u} finsetDiscreteCat.{u} ∧
      ¬ IsFamiliallyRepresentable finsetTypeFunctor.{u} ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck finsetDiscreteCat.{u})) ∧
    (IsStrictlyDisplayedFamilial z2ActionGroupoidCat.{u} ∧
      (∀ X : Type u, IsIdempotentComplete (z2ActionGroupoidCat.{u}.obj X)) ∧
      (∀ X : Type u,
        Nonempty (Quot (fun p q : Z2SquareGroupoid X ↦ Nonempty (p ≅ q)) ≃ Sym2 X)) ∧
      IsPresheafCategory.{u} (PresheafGrothendieck z2ActionGroupoidCat.{u})) := by
  sorry
end Mathoverflow414012
end
